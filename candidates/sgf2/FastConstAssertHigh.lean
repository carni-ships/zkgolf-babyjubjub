import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.DeferredGuard
import Solution.BabyJubJubScalarMulGF2.FastConstSub
import Solution.BabyJubJubScalarMulGF2.FastConstSubOpt
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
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
import Solution.BabyJubJubScalarMulGF2.RetainedSquareInterface
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLow
import Solution.BabyJubJubScalarMulGF2.RetainedSquareLowInterface
import Solution.BabyJubJubScalarMulGF2.SquareCallerWords
import Solution.BabyJubJubScalarMulGF2.SquareCost
import Solution.BabyJubJubScalarMulGF2.SquareCostEval
import Solution.BabyJubJubScalarMulGF2.TagOrigin
import Solution.BabyJubJubScalarMulGF2.TangentSquareBridge
import Solution.BabyJubJubScalarMulGF2.TangentSquareSkip
import Solution.BabyJubJubScalarMulGF2.TangentSquareWindowNZ

namespace GF2BatchTileTree
open GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq Point OnCurve)
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep Solution.BabyJubJubScalarMulGF2.WeierRnsStep Solution.BabyJubJubScalarMulGF2.Short
open Solution.BabyJubJubScalarMulGF2.LowWordTwentyNine Solution.BabyJubJubScalarMulGF2.GF2Witgen Solution.BabyJubJubScalarMulGF2.GF2WitgenRns Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf Solution.BabyJubJubScalarMulGF2.GF2RnsKara
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def tagUWord : Word 254 := constWord 254 tagUVal
def tagVWord : Word 254 := constWord 254 tagVVal

theorem tagUWord_val (env : Environment K) : wordVal env tagUWord = tagUVal := by
  rw [tagUWord, wordVal_constWord, Nat.mod_eq_of_lt (by unfold tagUVal; decide)]

theorem tagVWord_val (env : Environment K) : wordVal env tagVWord = tagVVal := by
  rw [tagVWord, wordVal_constWord, Nat.mod_eq_of_lt (by unfold tagVVal; decide)]

theorem tagUVal_lt_q : tagUVal < q := by unfold tagUVal q; decide
theorem tagVVal_lt_q : tagVVal < q := by unfold tagVVal q; decide

theorem reads_tagUWord (n : ℕ) : ReadsW n tagUWord := ReadsW.constWord n 254 tagUVal
theorem reads_tagVWord (n : ℕ) : ReadsW n tagVWord := ReadsW.constWord n 254 tagVVal

attribute [local irreducible] tagUVal tagVVal tagUWord tagVWord

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem count_add_zero (a : Count) : a + Count.zero = a := by cases a; rfl
private theorem pow2W_le_254 : pow2W ≤ 254 := by simp [pow2W]
private theorem pow2W_le_255 : pow2W ≤ 255 := by simp [pow2W]

/-! ## Retained square with constant first operand -/

private theorem squarePrefix_no31 : ∀ w ∈ HighWindow.squarePairPrefix, w ≠ 31 := by
  intro w hw
  simp only [HighWindow.squarePairPrefix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def retainedSquareOrigin (a e f k : RnsVal) : Circuit K Unit := do
  HighWindow.retainedSquareLow a (constRns tagUVal) e f k
  assertPairQuadLinZero HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ))
  assertMersQuadLinZero (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ))
  assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ))

def retainedSquareOriginCost : Count :=
  HighWindow.retainedSquareLowCost +
  (assertPairQuadLinZeroCost HighWindow.squarePairPrefix .sqr 0 2 q (4 * (q : ℤ) - (tagUVal : ℤ)) +
   assertMersQuadLinZeroCost 31 .sqr 0 2 q (4 * (q : ℤ) - (tagUVal : ℤ))) +
  assertFermVecQuadLinZeroCost fermWs .sqr 0 2 q (4 * (q : ℤ) - (tagUVal : ℤ))

def retainedSquareOriginElab : ℕ :=
  HighWindow.retainedSquareLowElab +
  (assertPairQuadLinZeroElab HighWindow.squarePairPrefix .sqr 0 2 q (4 * (q : ℤ) - (tagUVal : ℤ)) +
   (assertMersQuadLinZeroElab 31 .sqr 0 2 q (4 * (q : ℤ) - (tagUVal : ℤ)) +
    assertFermVecQuadLinZeroElab fermWs .sqr 0 2 q (4 * (q : ℤ) - (tagUVal : ℤ))))

theorem retainedSquareOrigin_cost (a e f k : RnsVal) :
    CostIs (retainedSquareOrigin a e f k) retainedSquareOriginCost := by
  unfold retainedSquareOrigin retainedSquareOriginCost
  refine costIs_eq (CostIs.bind (HighWindow.retainedSquareLow_cost a (constRns tagUVal) e f k) fun _ =>
    CostIs.bind (assertPairQuadLinZero_cost HighWindow.squarePrefix_pos
      (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
      [pairPrefix HighWindow.squarePairPrefix e.pairs,
       pairPrefix HighWindow.squarePairPrefix f.pairs]
      (pairPrefix HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))) fun _ =>
    CostIs.bind (assertMersQuadLinZero_cost (by decide)
      (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
      [pairLastM HighWindow.squarePairPrefix e.pairs,
       pairLastM HighWindow.squarePairPrefix f.pairs]
      (pairLastM HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))) fun _ =>
    assertFermVecQuadLinZero_cost fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
      (4 * (q : ℤ) - (tagUVal : ℤ))) ?_
  simp only [retainedSquareOriginCost, count_add_assoc, RnsQuad.kind, PairQuad.kind, FermQuad.kind,
    mersQuadKind, List.length_nil, List.length_cons, Nat.zero_add, Nat.add_zero]

theorem retainedSquareOrigin_elab (a e f k : RnsVal) :
    ElabSpec (retainedSquareOrigin a e f k) retainedSquareOriginElab := by
  unfold retainedSquareOrigin retainedSquareOriginElab
  exact ElabSpec.bind (HighWindow.retainedSquareLow_elab a (constRns tagUVal) e f k) fun _ =>
    ElabSpec.bind (assertPairQuadLinZero_elab HighWindow.squarePrefix_pos
      (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
      [pairPrefix HighWindow.squarePairPrefix e.pairs,
       pairPrefix HighWindow.squarePairPrefix f.pairs]
      (pairPrefix HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))) fun _ =>
    ElabSpec.bind (assertMersQuadLinZero_elab (by decide)
      (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
      [pairLastM HighWindow.squarePairPrefix e.pairs,
       pairLastM HighWindow.squarePairPrefix f.pairs]
      (pairLastM HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))) fun _ =>
    assertFermVecQuadLinZero_elab fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
      (4 * (q : ℤ) - (tagUVal : ℤ))

theorem retainedSquareOrigin_checked {aff : Prop} (a e f k : RnsVal)
    (ha : aff → RnsAffine a) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k) :
    Checked aff (retainedSquareOrigin a e f k) (fun _ => True) := by
  unfold retainedSquareOrigin
  refine Checked.bind (HighWindow.retainedSquareLow_checked a (constRns tagUVal) e f k
    ha (fun _ => constRns_affine tagUVal) he hf hk) fun _ _ => ?_
  refine Checked.bind (assertPairQuadLinZero_checked HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))
    (fun h => pairPrefix_affine _ _ (ha h).2.1)
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairPrefix_affine _ _ (he h).2.1
      · exact pairPrefix_affine _ _ (hf h).2.1)
    (fun h => pairPrefix_affine _ _ (hk h).2.1)) fun _ _ => ?_
  refine Checked.bind (assertMersQuadLinZero_checked (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))
    (fun h => pairLastM_affine _ _ (ha h).2.1)
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairLastM_affine _ _ (he h).2.1
      · exact pairLastM_affine _ _ (hf h).2.1)
    (fun h => pairLastM_affine _ _ (hk h).2.1)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_checked fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ))
    (fun h => (ha h).2.2) (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (he h).2.2
      · exact (hf h).2.2)
    (fun h => (hk h).2.2)

theorem retainedSquareOrigin_safe {n : ℕ} (a e f k : RnsVal)
    (ha : RnsReads n a) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k) :
    Safe n (retainedSquareOrigin a e f k) (fun _ _ => True) := by
  unfold retainedSquareOrigin
  refine Safe.bind (HighWindow.retainedSquareLow_safe a (constRns tagUVal) e f k
    ha (constRns_reads n tagUVal) he hf hk) fun m hm _ _ => ?_
  refine Safe.bind (assertPairQuadLinZero_safe HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))
    (pairPrefix_reads m HighWindow.squarePairPrefix _ (pairReads_mono hm ha.2.1))
    (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairPrefix_reads m HighWindow.squarePairPrefix _ (pairReads_mono hm he.2.1)
      · exact pairPrefix_reads m HighWindow.squarePairPrefix _ (pairReads_mono hm hf.2.1))
    (pairPrefix_reads m HighWindow.squarePairPrefix _ (pairReads_mono hm hk.2.1))) fun m2 hm2 _ _ => ?_
  have hm12 := le_trans hm hm2
  refine Safe.bind (assertMersQuadLinZero_safe (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q (4 * (q : ℤ) - (tagUVal : ℤ))
    (pairLastM_reads m2 HighWindow.squarePairPrefix _ (pairReads_mono hm12 ha.2.1))
    (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairLastM_reads m2 HighWindow.squarePairPrefix _ (pairReads_mono hm12 he.2.1)
      · exact pairLastM_reads m2 HighWindow.squarePairPrefix _ (pairReads_mono hm12 hf.2.1))
    (pairLastM_reads m2 HighWindow.squarePairPrefix _ (pairReads_mono hm12 hk.2.1))) fun m3 hm3 _ _ => ?_
  have hm123 := le_trans hm12 hm3
  exact assertFermVecQuadLinZero_safe fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ))
    (fermReads_mono hm123 ha.2.2) (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fermReads_mono hm123 he.2.2
      · exact fermReads_mono hm123 hf.2.2)
    (fermReads_mono hm123 hk.2.2)

private theorem retainedOrigin_pair_sound (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env a va) (he : RnsRepresents env e ve) (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
    soundJudge env
      (assertPairQuadLinZero HighWindow.squarePrefix_pos
        (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
        [pairPrefix HighWindow.squarePairPrefix e.pairs,
         pairPrefix HighWindow.squarePairPrefix f.pairs]
        (pairPrefix HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ)))
      (fun _ => ∀ m ∈ pairModList HighWindow.squarePairPrefix,
        (m : ℤ) ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  refine soundJudge.weaken (assertPairQuadLinZero_sound env HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairPrefix_represents env va HighWindow.squarePairPrefix a.pairs ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairPrefix_represents env ve HighWindow.squarePairPrefix e.pairs he.2.1)
      (List.Forall₂.cons (pairPrefix_represents env vf HighWindow.squarePairPrefix f.pairs hf.2.1) List.Forall₂.nil))
    (pairPrefix_represents env vk HighWindow.squarePairPrefix k.pairs hk.2.1)) fun _ h m hm => ?_
  have h' := h m hm
  simp only [List.sum_nil, List.sum_cons, add_zero] at h'
  convert h' using 1 <;> ring

private theorem retainedOrigin_pair_complete (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (he : RnsRepresents env.toEnvironment e ve)
    (hf : RnsRepresents env.toEnvironment f vf) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env
      (assertPairQuadLinZero HighWindow.squarePrefix_pos
        (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
        [pairPrefix HighWindow.squarePairPrefix e.pairs,
         pairPrefix HighWindow.squarePairPrefix f.pairs]
        (pairPrefix HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ))) (fun _ => True) := by
  have hz' : va * va + ([] : List ℤ).sum - [ve, vf].sum - (q : ℤ) * vk +
      (4 * (q : ℤ) - (tagUVal : ℤ)) = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  exact assertPairQuadLinZero_complete env HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairPrefix_represents env.toEnvironment va HighWindow.squarePairPrefix a.pairs ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairPrefix_represents env.toEnvironment ve HighWindow.squarePairPrefix e.pairs he.2.1)
      (List.Forall₂.cons (pairPrefix_represents env.toEnvironment vf HighWindow.squarePairPrefix f.pairs hf.2.1) List.Forall₂.nil))
    (pairPrefix_represents env.toEnvironment vk HighWindow.squarePairPrefix k.pairs hk.2.1) hz'

private theorem retainedOrigin_mers_sound (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env a va) (he : RnsRepresents env e ve) (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
    soundJudge env
      (assertMersQuadLinZero (by decide)
        (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
        [pairLastM HighWindow.squarePairPrefix e.pairs,
         pairLastM HighWindow.squarePairPrefix f.pairs]
        (pairLastM HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ)))
      (fun _ => (modVal .mers 31 : ℤ) ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  refine soundJudge.weaken (assertMersQuadLinZero_sound env (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairLastM_represents env va HighWindow.squarePairPrefix a.pairs ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairLastM_represents env ve HighWindow.squarePairPrefix e.pairs he.2.1)
      (List.Forall₂.cons (pairLastM_represents env vf HighWindow.squarePairPrefix f.pairs hf.2.1) List.Forall₂.nil))
    (pairLastM_represents env vk HighWindow.squarePairPrefix k.pairs hk.2.1)) fun _ h => ?_
  simp only [List.sum_nil, List.sum_cons, add_zero] at h
  convert h using 1 <;> ring

private theorem retainedOrigin_mers_complete (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (he : RnsRepresents env.toEnvironment e ve)
    (hf : RnsRepresents env.toEnvironment f vf) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env
      (assertMersQuadLinZero (by decide)
        (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
        [pairLastM HighWindow.squarePairPrefix e.pairs,
         pairLastM HighWindow.squarePairPrefix f.pairs]
        (pairLastM HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ))) (fun _ => True) := by
  have hz' : va * va + ([] : List ℤ).sum - [ve, vf].sum - (q : ℤ) * vk +
      (4 * (q : ℤ) - (tagUVal : ℤ)) = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  exact assertMersQuadLinZero_complete env (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairLastM_represents env.toEnvironment va HighWindow.squarePairPrefix a.pairs ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairLastM_represents env.toEnvironment ve HighWindow.squarePairPrefix e.pairs he.2.1)
      (List.Forall₂.cons (pairLastM_represents env.toEnvironment vf HighWindow.squarePairPrefix f.pairs hf.2.1) List.Forall₂.nil))
    (pairLastM_represents env.toEnvironment vk HighWindow.squarePairPrefix k.pairs hk.2.1) hz'

private theorem retainedOrigin_ferm_sound (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env a va) (he : RnsRepresents env e ve) (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
    soundJudge env
      (assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
        (4 * (q : ℤ) - (tagUVal : ℤ)))
      (fun _ => ∀ m ∈ fermModList fermWs, (m : ℤ) ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil)) hk.2.2) fun _ h m hm => ?_
  have h' := h m hm
  simp only [List.sum_nil, List.sum_cons, add_zero] at h'
  convert h' using 1 <;> ring

private theorem retainedOrigin_ferm_complete (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (he : RnsRepresents env.toEnvironment e ve)
    (hf : RnsRepresents env.toEnvironment f vf) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env
      (assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
        (4 * (q : ℤ) - (tagUVal : ℤ))) (fun _ => True) := by
  have hz' : va * va + ([] : List ℤ).sum - [ve, vf].sum - (q : ℤ) * vk +
      (4 * (q : ℤ) - (tagUVal : ℤ)) = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil)) hk.2.2 hz'

theorem retainedSquareOrigin_sound (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env a va) (he : RnsRepresents env e ve)
    (hf : RnsRepresents env f vf) (hk : RnsRepresents env k vk) :
    soundJudge env (retainedSquareOrigin a e f k)
      (fun _ => squareRetainedModulus ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  unfold retainedSquareOrigin
  refine soundJudge.bind (HighWindow.retainedSquareLow_sound env
    a (constRns tagUVal) e f k va (tagUVal : ℤ) ve vf vk ha (constRns_represents env tagUVal) he hf hk) fun _ hp => ?_
  refine soundJudge.bind (retainedOrigin_pair_sound env a e f k va ve vf vk ha he hf hk) fun _ hpair => ?_
  refine soundJudge.bind (retainedOrigin_mers_sound env a e f k va ve vf vk ha he hf hk) fun _ hlast => ?_
  refine soundJudge.weaken (retainedOrigin_ferm_sound env a e f k va ve vf vk ha he hf hk) fun _ hferm => ?_
  exact square_retained_modulus_dvd _ hp hpair hlast hferm

theorem retainedSquareOrigin_complete (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (he : RnsRepresents env.toEnvironment e ve)
    (hf : RnsRepresents env.toEnvironment f vf) (hk : RnsRepresents env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env (retainedSquareOrigin a e f k) (fun _ => True) := by
  unfold retainedSquareOrigin
  refine completeJudge.bind (HighWindow.retainedSquareLow_complete env
    a (constRns tagUVal) e f k va (tagUVal : ℤ) ve vf vk ha (constRns_represents env.toEnvironment tagUVal) he hf hk hz) fun _ _ => ?_
  refine completeJudge.bind (retainedOrigin_pair_complete env a e f k va ve vf vk ha he hf hk hz) fun _ _ => ?_
  refine completeJudge.bind (retainedOrigin_mers_complete env a e f k va ve vf vk ha he hf hk hz) fun _ _ => ?_
  exact retainedOrigin_ferm_complete env a e f k va ve vf vk ha he hf hk hz

private theorem retainedOrigin_pair_sound_skip (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env
      (assertPairQuadLinZero HighWindow.squarePrefix_pos
        (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
        [pairPrefix HighWindow.squarePairPrefix e.pairs,
         pairPrefix HighWindow.squarePairPrefix f.pairs]
        (pairPrefix HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ)))
      (fun _ => ∀ m ∈ pairModList HighWindow.squarePairPrefix,
        (m : ℤ) ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  refine soundJudge.weaken (assertPairQuadLinZero_sound env HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairPrefix_representsSkip env va HighWindow.squarePairPrefix a.pairs squarePrefix_no31 ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairPrefix_representsSkip env ve HighWindow.squarePairPrefix e.pairs squarePrefix_no31 he.2.1)
      (List.Forall₂.cons (pairPrefix_representsSkip env vf HighWindow.squarePairPrefix f.pairs squarePrefix_no31 hf.2.1) List.Forall₂.nil))
    (pairPrefix_representsSkip env vk HighWindow.squarePairPrefix k.pairs squarePrefix_no31 hk.2.1)) fun _ h m hm => ?_
  have h' := h m hm
  simp only [List.sum_nil, List.sum_cons, add_zero] at h'
  convert h' using 1 <;> ring

private theorem retainedOrigin_pair_complete_skip (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va) (he : RnsRepresentsSkip 31 env.toEnvironment e ve)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f vf) (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env
      (assertPairQuadLinZero HighWindow.squarePrefix_pos
        (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
        [pairPrefix HighWindow.squarePairPrefix e.pairs,
         pairPrefix HighWindow.squarePairPrefix f.pairs]
        (pairPrefix HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ))) (fun _ => True) := by
  have hz' : va * va + ([] : List ℤ).sum - [ve, vf].sum - (q : ℤ) * vk +
      (4 * (q : ℤ) - (tagUVal : ℤ)) = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  exact assertPairQuadLinZero_complete env HighWindow.squarePrefix_pos
    (.sqr (pairPrefix HighWindow.squarePairPrefix a.pairs)) []
    [pairPrefix HighWindow.squarePairPrefix e.pairs,
     pairPrefix HighWindow.squarePairPrefix f.pairs]
    (pairPrefix HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairPrefix_representsSkip env.toEnvironment va HighWindow.squarePairPrefix a.pairs squarePrefix_no31 ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairPrefix_representsSkip env.toEnvironment ve HighWindow.squarePairPrefix e.pairs squarePrefix_no31 he.2.1)
      (List.Forall₂.cons (pairPrefix_representsSkip env.toEnvironment vf HighWindow.squarePairPrefix f.pairs squarePrefix_no31 hf.2.1) List.Forall₂.nil))
    (pairPrefix_representsSkip env.toEnvironment vk HighWindow.squarePairPrefix k.pairs squarePrefix_no31 hk.2.1) hz'

private theorem retainedOrigin_mers_sound_skip (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env
      (assertMersQuadLinZero (by decide)
        (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
        [pairLastM HighWindow.squarePairPrefix e.pairs,
         pairLastM HighWindow.squarePairPrefix f.pairs]
        (pairLastM HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ)))
      (fun _ => (modVal .mers 31 : ℤ) ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  refine soundJudge.weaken (assertMersQuadLinZero_sound env (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairLastM_representsSkip env va HighWindow.squarePairPrefix a.pairs ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairLastM_representsSkip env ve HighWindow.squarePairPrefix e.pairs he.2.1)
      (List.Forall₂.cons (pairLastM_representsSkip env vf HighWindow.squarePairPrefix f.pairs hf.2.1) List.Forall₂.nil))
    (pairLastM_representsSkip env vk HighWindow.squarePairPrefix k.pairs hk.2.1)) fun _ h => ?_
  simp only [List.sum_nil, List.sum_cons, add_zero] at h
  convert h using 1 <;> ring

private theorem retainedOrigin_mers_complete_skip (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va) (he : RnsRepresentsSkip 31 env.toEnvironment e ve)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f vf) (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env
      (assertMersQuadLinZero (by decide)
        (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
        [pairLastM HighWindow.squarePairPrefix e.pairs,
         pairLastM HighWindow.squarePairPrefix f.pairs]
        (pairLastM HighWindow.squarePairPrefix k.pairs) q
        (4 * (q : ℤ) - (tagUVal : ℤ))) (fun _ => True) := by
  have hz' : va * va + ([] : List ℤ).sum - [ve, vf].sum - (q : ℤ) * vk +
      (4 * (q : ℤ) - (tagUVal : ℤ)) = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  exact assertMersQuadLinZero_complete env (by decide)
    (some (pairLastM HighWindow.squarePairPrefix a.pairs, none)) []
    [pairLastM HighWindow.squarePairPrefix e.pairs,
     pairLastM HighWindow.squarePairPrefix f.pairs]
    (pairLastM HighWindow.squarePairPrefix k.pairs) q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, pairLastM_representsSkip env.toEnvironment va HighWindow.squarePairPrefix a.pairs ha.2.1, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons (pairLastM_representsSkip env.toEnvironment ve HighWindow.squarePairPrefix e.pairs he.2.1)
      (List.Forall₂.cons (pairLastM_representsSkip env.toEnvironment vf HighWindow.squarePairPrefix f.pairs hf.2.1) List.Forall₂.nil))
    (pairLastM_representsSkip env.toEnvironment vk HighWindow.squarePairPrefix k.pairs hk.2.1) hz'

private theorem retainedOrigin_ferm_sound_skip (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env
      (assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
        (4 * (q : ℤ) - (tagUVal : ℤ)))
      (fun _ => ∀ m ∈ fermModList fermWs, (m : ℤ) ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil)) hk.2.2) fun _ h m hm => ?_
  have h' := h m hm
  simp only [List.sum_nil, List.sum_cons, add_zero] at h'
  convert h' using 1 <;> ring

private theorem retainedOrigin_ferm_complete_skip (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va) (he : RnsRepresentsSkip 31 env.toEnvironment e ve)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f vf) (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env
      (assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
        (4 * (q : ℤ) - (tagUVal : ℤ))) (fun _ => True) := by
  have hz' : va * va + ([] : List ℤ).sum - [ve, vf].sum - (q : ℤ) * vk +
      (4 * (q : ℤ) - (tagUVal : ℤ)) = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr a.ferms) [] [e.ferms, f.ferms] k.ferms q
    (4 * (q : ℤ) - (tagUVal : ℤ)) (va * va) vk [] [ve, vf]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons he.2.2 (List.Forall₂.cons hf.2.2 List.Forall₂.nil)) hk.2.2 hz'

theorem retainedSquareOrigin_sound_skip (env : Environment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env a va) (he : RnsRepresentsSkip 31 env e ve)
    (hf : RnsRepresentsSkip 31 env f vf) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquareOrigin a e f k)
      (fun _ => squareRetainedModulus ∣ va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ)) := by
  unfold retainedSquareOrigin
  refine soundJudge.bind (HighWindow.retainedSquareLow_sound_skip env
    a (constRns tagUVal) e f k va (tagUVal : ℤ) ve vf vk ha
    (rnsRepresents_skip 31 env (constRns_represents env tagUVal)) he hf hk) fun _ hp => ?_
  refine soundJudge.bind (retainedOrigin_pair_sound_skip env a e f k va ve vf vk ha he hf hk) fun _ hpair => ?_
  refine soundJudge.bind (retainedOrigin_mers_sound_skip env a e f k va ve vf vk ha he hf hk) fun _ hlast => ?_
  refine soundJudge.weaken (retainedOrigin_ferm_sound_skip env a e f k va ve vf vk ha he hf hk) fun _ hferm => ?_
  exact square_retained_modulus_dvd _ hp hpair hlast hferm

theorem retainedSquareOrigin_complete_skip (env : ProverEnvironment K) (a e f k : RnsVal) (va ve vf vk : ℤ)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va) (he : RnsRepresentsSkip 31 env.toEnvironment e ve)
    (hf : RnsRepresentsSkip 31 env.toEnvironment f vf) (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - ((tagUVal : ℤ) + ve + vf) - (q : ℤ) * vk + 4 * (q : ℤ) = 0) :
    completeJudge env (retainedSquareOrigin a e f k) (fun _ => True) := by
  unfold retainedSquareOrigin
  refine completeJudge.bind (HighWindow.retainedSquareLow_complete_skip env
    a (constRns tagUVal) e f k va (tagUVal : ℤ) ve vf vk ha
    (rnsRepresents_skip 31 env.toEnvironment (constRns_represents env.toEnvironment tagUVal)) he hf hk hz) fun _ _ => ?_
  refine completeJudge.bind (retainedOrigin_pair_complete_skip env a e f k va ve vf vk ha he hf hk hz) fun _ _ => ?_
  refine completeJudge.bind (retainedOrigin_mers_complete_skip env a e f k va ve vf vk ha he hf hk hz) fun _ _ => ?_
  exact retainedOrigin_ferm_complete_skip env a e f k va ve vf vk ha he hf hk hz


/-! ## Integrated / word square and highX3 origin -/

private theorem seqCost {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : Count)
    (hc : CostIs c cc) (hd : CostIs d cd) :
    CostIs (do c; let _ ← d; pure ()) (cc + cd) := by
  refine costIs_eq (CostIs.bind hc fun _ => CostIs.bind hd fun _ => CostIs.pure ()) ?_
  cases cc; cases cd; rfl

private theorem seqElab {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : ℕ)
    (hc : ElabSpec c cc) (hd : ElabSpec d cd) :
    ElabSpec (do c; let _ ← d; pure ()) (cc + cd) := by
  exact ElabSpec.eq (ElabSpec.bind hc fun _ => ElabSpec.bind hd fun _ => ElabSpec.pure ()) (by omega)

private theorem seqChecked {α : Type} {aff : Prop} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Checked aff c (fun _ => True)) (hd : Checked aff d (fun _ => True)) :
    Checked aff (do c; let _ ← d; pure ()) (fun _ => True) := by
  exact Checked.bind hc fun _ _ => Checked.bind hd fun _ _ => Checked.pure () (fun _ => trivial)

private theorem seqSafe {α : Type} {n : ℕ} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Safe n c (fun _ _ => True)) (hd : ∀ m, n ≤ m → Safe m d (fun _ _ => True)) :
    Safe n (do c; let _ ← d; pure ()) (fun _ _ => True) := by
  exact Safe.bind hc fun m hm _ _ => Safe.bind (hd m hm) fun _ _ _ _ => Safe.pure () (fun _ _ => trivial)


private theorem list_of_word {n : ℕ} (P : Wire → Prop) (v : Word n) (hv : ∀ i : Fin n, P v[i]) : ∀ x ∈ v.toList, P x := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hin : i < n := by simpa using hi
  rw [← he, Vector.getElem_toList]
  exact hv ⟨i, hin⟩

private theorem affine_list_word {n : ℕ} (v : Word n) (hv : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW v) : AffineList v.toList := by
  apply list_of_word
  intro i
  exact hv i.val i.isLt

private theorem reads_list_word {m n : ℕ} (v : Word n) (hv : ReadsW m v) : ReadsList m v.toList := by
  apply list_of_word
  intro i
  exact hv i.val i.isLt

def integratedSquareOrigin (a e f k : RnsVal) (x : Word 33) (kw : Word 35) : Circuit K Unit := do
  retainedSquareOrigin a e f k
  let _ ← squareWindowNZ1 x.toList kw.toList 33
  pure ()

def integratedSquareOriginCost (a e f k : RnsVal) (x : Word 33) (kw : Word 35) : Count :=
  retainedSquareOriginCost + squareWindowNZ1CostConst

def integratedSquareOriginElab (x : Word 33) (kw : Word 35) : ℕ :=
  retainedSquareOriginElab + squareWindowNZ1ElabConst

theorem integratedSquareOrigin_cost (a e f k : RnsVal) (x : Word 33) (kw : Word 35) :
    CostIs (integratedSquareOrigin a e f k x kw) (retainedSquareOriginCost + squareWindowNZ1CostConst) := by
  unfold integratedSquareOrigin
  exact seqCost _ _ _ _ (retainedSquareOrigin_cost a e f k)
    (squareWindowNZ1_cost_const x kw)

theorem integratedSquareOrigin_elab (a e f k : RnsVal) (x : Word 33) (kw : Word 35) :
    ElabSpec (integratedSquareOrigin a e f k x kw) (retainedSquareOriginElab + squareWindowNZ1ElabConst) := by
  unfold integratedSquareOrigin
  exact seqElab _ _ _ _ (retainedSquareOrigin_elab a e f k)
    (squareWindowNZ1_elab_eq x kw)

theorem integratedSquareOrigin_checked {aff : Prop} (a e f k : RnsVal) (x : Word 33) (kw : Word 35)
    (ha : aff → RnsAffine a) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (integratedSquareOrigin a e f k x kw) (fun _ => True) := by
  unfold integratedSquareOrigin
  refine seqChecked _ _ (retainedSquareOrigin_checked a e f k ha he hf hk) ?_
  exact Checked.weaken (squareWindowNZ1_checked x.toList kw.toList 33
    (fun h => affine_list_word x (hx h))
    (fun h => affine_list_word kw (hkw h))) (fun _ _ => trivial)

theorem integratedSquareOrigin_safe {n : ℕ} (a e f k : RnsVal) (x : Word 33) (kw : Word 35)
    (ha : RnsReads n a) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hkw : ReadsW n kw) :
    Safe n (integratedSquareOrigin a e f k x kw) (fun _ _ => True) := by
  unfold integratedSquareOrigin
  refine seqSafe _ _ (retainedSquareOrigin_safe a e f k ha he hf hk) ?_
  intro m hm
  exact Safe.weaken (squareWindowNZ1_safe x.toList kw.toList 33
    (reads_list_word x (fun i hi => (hx i hi).mono hm))
    (reads_list_word kw (fun i hi => (hkw i hi).mono hm)))
    (fun _ _ _ => trivial)

theorem integratedSquareOrigin_sound_skip (env : Environment K)
    (a e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (v w : ℤ) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env a (wordVal env (xlo ++ xhi)))
    (he : RnsRepresentsSkip 31 env e v) (hf : RnsRepresentsSkip 31 env f w)
    (hk : RnsRepresentsSkip 31 env k (wordVal env (klo ++ khi))) :
    soundJudge env (integratedSquareOrigin a e f k xhi khi)
      (fun _ => squareResidual env (xlo ++ xhi) (klo ++ khi) (tagUVal : ℤ) v w = 0) := by
  unfold integratedSquareOrigin
  refine soundJudge.bind (retainedSquareOrigin_sound_skip env a e f k _ v w _ ha he hf hk) fun _ hdv => ?_
  have hdv' : squareRetainedModulus ∣ squareResidual env (xlo ++ xhi) (klo ++ khi) (tagUVal : ℤ) v w := by
    have hq : (q : ℤ) = certQ := by rfl
    convert hdv using 1 <;> dsimp only [squareResidual] <;> rw [← hq] <;> ring
  have hu : 0 ≤ (tagUVal : ℤ) ∧ (tagUVal : ℤ) < certT := by
    constructor
    · exact Nat.cast_nonneg _
    · change (tagUVal : ℤ) < (2 : ℤ)^254
      exact_mod_cast lt_trans tagUVal_lt_q q_lt_2_254
  refine soundJudge.bind (squareWindowNZ1_sound_concrete env xlo xhi klo khi (tagUVal : ℤ) v w hu hv hw hdv') fun _ hz => ?_
  exact soundJudge.pure () hz

theorem integratedSquareOrigin_complete_skip (env : ProverEnvironment K)
    (a e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (v w : ℤ) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment (xlo ++ xhi)))
    (he : RnsRepresentsSkip 31 env.toEnvironment e v) (hf : RnsRepresentsSkip 31 env.toEnvironment f w)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment (klo ++ khi)))
    (hz : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi) (tagUVal : ℤ) v w = 0) :
    completeJudge env (integratedSquareOrigin a e f k xhi khi) (fun _ => True) := by
  unfold integratedSquareOrigin
  have hz' : (wordVal env.toEnvironment (xlo ++ xhi) : ℤ) * wordVal env.toEnvironment (xlo ++ xhi) -
      ((tagUVal : ℤ) + v + w) - (q : ℤ) * wordVal env.toEnvironment (klo ++ khi) + 4 * (q : ℤ) = 0 := by
    have hq : (q : ℤ) = certQ := by rfl
    dsimp only [squareResidual] at hz
    rw [← hq] at hz
    linarith
  refine completeJudge.bind (retainedSquareOrigin_complete_skip env a e f k
    (wordVal env.toEnvironment (xlo ++ xhi)) v w (wordVal env.toEnvironment (klo ++ khi))
    ha he hf hk hz') fun _ _ => ?_
  have hu : 0 ≤ (tagUVal : ℤ) ∧ (tagUVal : ℤ) < certT := by
    constructor
    · exact Nat.cast_nonneg _
    · have h : tagUVal < 2 ^ 254 := lt_trans tagUVal_lt_q q_lt_2_254
      change (tagUVal : ℤ) < (2 : ℤ)^254
      exact_mod_cast h
  refine completeJudge.bind (squareWindowNZ1_complete_concrete env xlo xhi klo khi (tagUVal : ℤ) v w hu hv hw hz) fun _ _ => ?_
  exact completeJudge.pure () trivial

def wordSquareOrigin (a e f k : RnsVal) (x : Word 254) (kw : Word 255) : Circuit K Unit :=
  integratedSquareOrigin a e f k (squareXHigh x) (squareKHigh kw)

theorem wordSquareOrigin_cost (a e f k : RnsVal) (x : Word 254) (kw : Word 255) :
    CostIs (wordSquareOrigin a e f k x kw) (retainedSquareOriginCost + ⟨485, 515⟩) := by
  simpa only [wordSquareOrigin, squareWindowNZ1CostConst]
    using integratedSquareOrigin_cost a e f k (squareXHigh x) (squareKHigh kw)

theorem wordSquareOrigin_elab (a e f k : RnsVal) (x : Word 254) (kw : Word 255) :
    ElabSpec (wordSquareOrigin a e f k x kw) (retainedSquareOriginElab + 485) := by
  simpa only [wordSquareOrigin, squareWindowNZ1ElabConst, squareWindowNZ1CostConst]
    using integratedSquareOrigin_elab a e f k (squareXHigh x) (squareKHigh kw)

theorem wordSquareOrigin_checked {aff : Prop} (a e f k : RnsVal) (x : Word 254) (kw : Word 255)
    (ha : aff → RnsAffine a) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (wordSquareOrigin a e f k x kw) (fun _ => True) := by
  apply integratedSquareOrigin_checked a e f k (squareXHigh x) (squareKHigh kw) ha he hf hk
  · intro h; exact affine_sliceWord 221 33 (hx h)
  · intro h; exact affine_sliceWord 221 35 (hkw h)

theorem wordSquareOrigin_safe {n : ℕ} (a e f k : RnsVal) (x : Word 254) (kw : Word 255)
    (ha : RnsReads n a) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hkw : ReadsW n kw) :
    Safe n (wordSquareOrigin a e f k x kw) (fun _ _ => True) := by
  exact integratedSquareOrigin_safe a e f k (squareXHigh x) (squareKHigh kw) ha he hf hk
    (reads_sliceWord 221 33 hx) (reads_sliceWord 221 35 hkw)

theorem wordSquareOrigin_sound_skip (env : Environment K)
    (a e f k : RnsVal) (x v w : Word 254) (kw : Word 255)
    (ha : RnsRepresentsSkip 31 env a (wordVal env x))
    (he : RnsRepresentsSkip 31 env e (wordVal env v))
    (hf : RnsRepresentsSkip 31 env f (wordVal env w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquareOrigin a e f k x kw)
      (fun _ => (wordVal env x : ℤ) * wordVal env x -
        ((wordVal env tagUWord : ℤ) + (wordVal env v + wordVal env w)) -
        (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  have ha' : RnsRepresentsSkip 31 env a (wordVal env (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env k (wordVal env (squareKLow kw ++ squareKHigh kw)) := by
    simpa only [squareK_val] using hk
  have hs := integratedSquareOrigin_sound_skip env a e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw) (squareKHigh kw) (wordVal env v) (wordVal env w)
    (word254_bound_sk env v) (word254_bound_sk env w) ha' he hf hk'
  have hq : (q : ℤ) = certQ := by rfl
  have htw : (wordVal env tagUWord : ℤ) = (tagUVal : ℤ) := by rw [tagUWord_val]
  change soundJudge env (integratedSquareOrigin a e f k (squareXHigh x) (squareKHigh kw)) _
  convert hs using 1
  funext z
  apply propext
  simp only [squareResidual, squareX_split, squareK_val, ← hq, htw]
  constructor <;> intro h <;> linarith

theorem wordSquareOrigin_complete_skip (env : ProverEnvironment K)
    (a e f k : RnsVal) (x v w : Word 254) (kw : Word 255)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment x))
    (he : RnsRepresentsSkip 31 env.toEnvironment e (wordVal env.toEnvironment v))
    (hf : RnsRepresentsSkip 31 env.toEnvironment f (wordVal env.toEnvironment w))
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment kw))
    (hz : (wordVal env.toEnvironment x : ℤ) * wordVal env.toEnvironment x -
        ((wordVal env.toEnvironment tagUWord : ℤ) + (wordVal env.toEnvironment v + wordVal env.toEnvironment w)) -
        (q : ℤ) * wordVal env.toEnvironment kw + 4 * (q : ℤ) = 0) :
    completeJudge env (wordSquareOrigin a e f k x kw) (fun _ => True) := by
  have ha' : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment (squareKLow kw ++ squareKHigh kw)) := by
    simpa only [squareK_val] using hk
  have hz' : squareResidual env.toEnvironment (squareXLow x ++ squareXHigh x) (squareKLow kw ++ squareKHigh kw)
      (tagUVal : ℤ) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w) = 0 := by
    dsimp only [squareResidual]
    rw [squareX_split, squareK_val]
    have hq : (q : ℤ) = certQ := by rfl
    have htw : (wordVal env.toEnvironment tagUWord : ℤ) = (tagUVal : ℤ) := by rw [tagUWord_val]
    rw [← hq, ← htw]
    linarith
  exact integratedSquareOrigin_complete_skip env a e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw) (squareKHigh kw) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w)
    (word254_bound_sk env.toEnvironment v) (word254_bound_sk env.toEnvironment w) ha' he hf hk' hz'

private theorem fq_of_Z_origin {lam x2 x3 k2 : ℕ}
    (h : (lam : ℤ) * (lam : ℤ) - ((tagUVal : ℤ) + ((x2 : ℤ) + (x3 : ℤ))) -
      (q : ℤ) * (k2 : ℤ) + 4 * (q : ℤ) = 0) :
    (x3 : Fq) = (lam : Fq) ^ 2 - (tagUVal : Fq) - (x2 : Fq) := by
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc


def integratedSquareOriginK33 (a e f k : RnsVal) (x : Word 33) (k33 : Word 33) : Circuit K Unit := do
  retainedSquareOrigin a e f k
  let _ ← squareWindowNZ1K33 x.toList k33.toList 33
  pure ()

def wordSquareOriginK2Cost : Count := retainedSquareOriginCost + squareWindowNZ1K33CostConst
def wordSquareOriginK2Elab : ℕ := retainedSquareOriginElab + squareWindowNZ1K33ElabConst

theorem integratedSquareOriginK33_cost (a e f k : RnsVal) (x : Word 33) (k33 : Word 33) :
    CostIs (integratedSquareOriginK33 a e f k x k33) wordSquareOriginK2Cost := by
  unfold integratedSquareOriginK33 wordSquareOriginK2Cost
  exact seqCost _ _ _ _ (retainedSquareOrigin_cost a e f k)
    (squareWindowNZ1K33_cost_const x k33)

theorem integratedSquareOriginK33_elab (a e f k : RnsVal) (x : Word 33) (k33 : Word 33) :
    ElabSpec (integratedSquareOriginK33 a e f k x k33) wordSquareOriginK2Elab := by
  unfold integratedSquareOriginK33 wordSquareOriginK2Elab
  exact seqElab _ _ _ _ (retainedSquareOrigin_elab a e f k)
    (squareWindowNZ1K33_elab_eq x k33)

theorem integratedSquareOriginK33_checked {aff : Prop} (a e f k : RnsVal) (x : Word 33) (k33 : Word 33)
    (ha : aff → RnsAffine a) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hk33 : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW k33) :
    Checked aff (integratedSquareOriginK33 a e f k x k33) (fun _ => True) := by
  unfold integratedSquareOriginK33
  refine seqChecked _ _ (retainedSquareOrigin_checked a e f k ha he hf hk) ?_
  exact Checked.weaken (squareWindowNZ1K33_checked x.toList k33.toList 33
    (fun h => affine_list_word x (hx h))
    (fun h => affine_list_word k33 (hk33 h))) (fun _ _ => trivial)

theorem integratedSquareOriginK33_safe {n : ℕ} (a e f k : RnsVal) (x : Word 33) (k33 : Word 33)
    (ha : RnsReads n a) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hk33 : ReadsW n k33) :
    Safe n (integratedSquareOriginK33 a e f k x k33) (fun _ _ => True) := by
  unfold integratedSquareOriginK33
  refine seqSafe _ _ (retainedSquareOrigin_safe a e f k ha he hf hk) ?_
  intro m hm
  exact Safe.weaken (squareWindowNZ1K33_safe x.toList k33.toList 33
    (reads_list_word x (fun i hi => (hx i hi).mono hm))
    (reads_list_word k33 (fun i hi => (hk33 i hi).mono hm)))
    (fun _ _ _ => trivial)

theorem integratedSquareOriginK33_sound_skip (env : Environment K)
    (a e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 33)
    (v w : ℤ) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env a (wordVal env (xlo ++ xhi)))
    (he : RnsRepresentsSkip 31 env e v) (hf : RnsRepresentsSkip 31 env f w)
    (hk : RnsRepresentsSkip 31 env k (wordVal env (klo ++ (khi ++ zeroWord 2)))) :
    soundJudge env (integratedSquareOriginK33 a e f k xhi khi)
      (fun _ => squareResidual env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) (tagUVal : ℤ) v w = 0) := by
  unfold integratedSquareOriginK33
  refine soundJudge.bind (retainedSquareOrigin_sound_skip env a e f k _ v w _ ha he hf hk) fun _ hdv => ?_
  have hdv' : squareRetainedModulus ∣ squareResidual env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) (tagUVal : ℤ) v w := by
    have hq : (q : ℤ) = certQ := by rfl
    convert hdv using 1 <;> dsimp only [squareResidual] <;> rw [← hq] <;> ring
  have hu : 0 ≤ (tagUVal : ℤ) ∧ (tagUVal : ℤ) < certT := by
    constructor
    · exact Nat.cast_nonneg _
    · change (tagUVal : ℤ) < (2 : ℤ)^254
      exact_mod_cast lt_trans tagUVal_lt_q q_lt_2_254
  refine soundJudge.bind (squareWindowNZ1K33_sound_concrete env xlo xhi klo khi
    (tagUVal : ℤ) v w hu hv hw hdv') fun _ hz => ?_
  exact soundJudge.pure () hz

theorem integratedSquareOriginK33_complete_skip (env : ProverEnvironment K)
    (a e f k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 33)
    (v w : ℤ) (hv : 0 ≤ v ∧ v < certT) (hw : 0 ≤ w ∧ w < certT)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment (xlo ++ xhi)))
    (he : RnsRepresentsSkip 31 env.toEnvironment e v) (hf : RnsRepresentsSkip 31 env.toEnvironment f w)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2))))
    (hz : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) (tagUVal : ℤ) v w = 0) :
    completeJudge env (integratedSquareOriginK33 a e f k xhi khi) (fun _ => True) := by
  unfold integratedSquareOriginK33
  have hz' : (wordVal env.toEnvironment (xlo ++ xhi) : ℤ) * wordVal env.toEnvironment (xlo ++ xhi) -
      ((tagUVal : ℤ) + v + w) - (q : ℤ) * wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2)) + 4 * (q : ℤ) = 0 := by
    have hq : (q : ℤ) = certQ := by rfl
    dsimp only [squareResidual] at hz
    rw [← hq] at hz
    linarith
  refine completeJudge.bind (retainedSquareOrigin_complete_skip env a e f k
    (wordVal env.toEnvironment (xlo ++ xhi)) v w
    (wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2))) ha he hf hk hz') fun _ _ => ?_
  have hu : 0 ≤ (tagUVal : ℤ) ∧ (tagUVal : ℤ) < certT := by
    constructor
    · exact Nat.cast_nonneg _
    · have h : tagUVal < 2 ^ 254 := lt_trans tagUVal_lt_q q_lt_2_254
      change (tagUVal : ℤ) < (2 : ℤ)^254
      exact_mod_cast h
  refine completeJudge.bind (squareWindowNZ1K33_complete_concrete_true env xlo xhi klo khi
    (tagUVal : ℤ) v w hu hv hw hz) fun _ _ => ?_
  exact completeJudge.pure () trivial

def wordSquareOriginK2 (a e f k : RnsVal) (x : Word 254) (kw : Word 254) : Circuit K Unit :=
  integratedSquareOriginK33 a e f k (squareXHigh x) (squareKHigh33 kw)

theorem wordSquareOriginK2_cost (a e f k : RnsVal) (x kw : Word 254) :
    CostIs (wordSquareOriginK2 a e f k x kw) wordSquareOriginK2Cost :=
  integratedSquareOriginK33_cost a e f k (squareXHigh x) (squareKHigh33 kw)

theorem wordSquareOriginK2_elab (a e f k : RnsVal) (x kw : Word 254) :
    ElabSpec (wordSquareOriginK2 a e f k x kw) wordSquareOriginK2Elab :=
  integratedSquareOriginK33_elab a e f k (squareXHigh x) (squareKHigh33 kw)

theorem wordSquareOriginK2_checked {aff : Prop} (a e f k : RnsVal) (x kw : Word 254)
    (ha : aff → RnsAffine a) (he : aff → RnsAffine e) (hf : aff → RnsAffine f) (hk : aff → RnsAffine k)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (wordSquareOriginK2 a e f k x kw) (fun _ => True) := by
  apply integratedSquareOriginK33_checked a e f k (squareXHigh x) (squareKHigh33 kw) ha he hf hk
  · intro h; exact affine_sliceWord 221 33 (hx h)
  · intro h; exact Solution.BabyJubJubScalarMulGF2.GF2RnsOps.affine_sliceWord 221 33 (hkw h)

theorem wordSquareOriginK2_safe {n : ℕ} (a e f k : RnsVal) (x kw : Word 254)
    (ha : RnsReads n a) (he : RnsReads n e) (hf : RnsReads n f) (hk : RnsReads n k)
    (hx : ReadsW n x) (hkw : ReadsW n kw) :
    Safe n (wordSquareOriginK2 a e f k x kw) (fun _ _ => True) := by
  exact integratedSquareOriginK33_safe a e f k (squareXHigh x) (squareKHigh33 kw) ha he hf hk
    (reads_sliceWord 221 33 hx) (Solution.BabyJubJubScalarMulGF2.GF2RnsOps.reads_sliceWord 221 33 hkw)

theorem wordSquareOriginK2_sound_skip (env : Environment K)
    (a e f k : RnsVal) (x v w : Word 254) (kw : Word 254)
    (ha : RnsRepresentsSkip 31 env a (wordVal env x))
    (he : RnsRepresentsSkip 31 env e (wordVal env v))
    (hf : RnsRepresentsSkip 31 env f (wordVal env w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquareOriginK2 a e f k x kw)
      (fun _ => (wordVal env x : ℤ) * wordVal env x -
        ((wordVal env tagUWord : ℤ) + (wordVal env v + wordVal env w)) -
        (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) = wordVal env kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have ha' : RnsRepresentsSkip 31 env a (wordVal env (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env k (wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))) := by
    rw [hkval]; exact hk
  have hs := integratedSquareOriginK33_sound_skip env a e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw255) (squareKHigh33 kw) (wordVal env v) (wordVal env w)
    (word254_bound_sk env v) (word254_bound_sk env w) ha' he hf hk'
  have hq : (q : ℤ) = certQ := by rfl
  have htw : (wordVal env tagUWord : ℤ) = (tagUVal : ℤ) := by rw [tagUWord_val]
  change soundJudge env (integratedSquareOriginK33 a e f k (squareXHigh x) (squareKHigh33 kw)) _
  convert hs using 1
  funext z
  apply propext
  simp only [squareResidual, squareX_split, ← hq, htw]
  rw [hkval]
  constructor <;> intro h <;> linarith

theorem wordSquareOriginK2_complete_skip (env : ProverEnvironment K)
    (a e f k : RnsVal) (x v w : Word 254) (kw : Word 254)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment x))
    (he : RnsRepresentsSkip 31 env.toEnvironment e (wordVal env.toEnvironment v))
    (hf : RnsRepresentsSkip 31 env.toEnvironment f (wordVal env.toEnvironment w))
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment kw))
    (hz : (wordVal env.toEnvironment x : ℤ) * wordVal env.toEnvironment x -
        ((wordVal env.toEnvironment tagUWord : ℤ) + (wordVal env.toEnvironment v + wordVal env.toEnvironment w)) -
        (q : ℤ) * wordVal env.toEnvironment kw + 4 * (q : ℤ) = 0) :
    completeJudge env (wordSquareOriginK2 a e f k x kw) (fun _ => True) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env.toEnvironment (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) =
      wordVal env.toEnvironment kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have ha' : RnsRepresentsSkip 31 env.toEnvironment a
      (wordVal env.toEnvironment (squareXLow x ++ squareXHigh x)) := by
    simpa only [squareX_split] using ha
  have hk' : RnsRepresentsSkip 31 env.toEnvironment k
      (wordVal env.toEnvironment (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))) := by
    rw [hkval]; exact hk
  have hz' : squareResidual env.toEnvironment (squareXLow x ++ squareXHigh x)
      (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))
      (tagUVal : ℤ) (wordVal env.toEnvironment v) (wordVal env.toEnvironment w) = 0 := by
    dsimp only [squareResidual]
    rw [squareX_split, hkval]
    have hq : (q : ℤ) = certQ := by rfl
    have htw : (wordVal env.toEnvironment tagUWord : ℤ) = (tagUVal : ℤ) := by rw [tagUWord_val]
    rw [← hq, ← htw]
    linarith
  exact integratedSquareOriginK33_complete_skip env a e f k (squareXLow x) (squareXHigh x)
    (squareKLow kw255) (squareKHigh33 kw)
    (wordVal env.toEnvironment v) (wordVal env.toEnvironment w)
    (word254_bound_sk env.toEnvironment v) (word254_bound_sk env.toEnvironment w)
    ha' he hf hk' hz'

def highX3Origin (lam x2 : Word 254) (lamR x2R : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let (x3, k2) ← witnessPair508 (weierX3IR508 lam tagUWord x2)
  let x3R ← toRns x3
  let k2R ← fastToRnsSkip31 k2
  wordSquareOriginK2 lamR x2R x3R k2R lam k2
  pure (x3, x3R)

def highX3OriginCost : Count :=
  (⟨508, 0⟩ : Count) + toRnsCost 254 + fastToRnsSkip31Cost 254 + wordSquareOriginK2Cost
def highX3OriginElab : ℕ :=
  508 + toRnsElab 254 + fastToRnsSkip31Elab 254 + wordSquareOriginK2Elab

theorem highX3Origin_cost (lam x2 : Word 254) (lamR x2R : RnsVal) :
    CostIs (highX3Origin lam x2 lamR x2R) highX3OriginCost := by
  unfold highX3Origin
  refine costIs_eq (CostIs.bind (witnessPair508_cost _) fun p2 =>
    CostIs.bind (toRns_cost p2.1) fun x3R =>
    CostIs.bind (fastToRnsSkip31_cost p2.2) fun k2R =>
    CostIs.bind (wordSquareOriginK2_cost lamR x2R x3R k2R lam p2.2) fun _ =>
    CostIs.pure _) ?_
  dsimp only [highX3OriginCost]
  simp only [count_add_assoc, count_add_zero]

theorem highX3Origin_elab (lam x2 : Word 254) (lamR x2R : RnsVal) :
    ElabSpec (highX3Origin lam x2 lamR x2R) highX3OriginElab := by
  unfold highX3Origin
  refine ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p2 =>
    ElabSpec.bind (toRns_elab p2.1) fun x3R =>
    ElabSpec.bind (fastToRnsSkip31_elab p2.2) fun k2R =>
    ElabSpec.bind (wordSquareOriginK2_elab lamR x2R x3R k2R lam p2.2) fun _ =>
    ElabSpec.pure _) ?_
  dsimp only [highX3OriginElab]; omega

theorem highX3Origin_checked {aff : Prop} (lam x2 : Word 254) (lamR x2R : RnsVal)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hlamR : aff → RnsAffine lamR) (hx2R : aff → RnsAffine x2R) :
    Checked aff (highX3Origin lam x2 lamR x2R)
      (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold highX3Origin
  exact Checked.bind (witnessPair508_checked _ (isIR_weierX3IR508 lam tagUWord x2)) fun p2 hp2 =>
    Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R =>
    Checked.bind (fastToRnsSkip31_checked (fun h => (hp2 h).2)) fun k2R hk2R =>
    Checked.bind (wordSquareOriginK2_checked lamR x2R x3R k2R lam p2.2 hlamR hx2R hx3R hk2R hlam (fun h => (hp2 h).2)) fun _ _ =>
    Checked.pure (p2.1, x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem highX3Origin_safe {m : ℕ} (lam x2 : Word 254) (lamR x2R : RnsVal)
    (hlam : ReadsW m lam) (hx2 : ReadsW m x2)
    (hlamR : RnsReads m lamR) (hx2R : RnsReads m x2R) :
    Safe m (highX3Origin lam x2 lamR x2R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  unfold highX3Origin
  refine Safe.bind (witnessPair508_safe (weierX3IR508 lam tagUWord x2) (fun k hk _ _ hag =>
    eval_weierX3IR508_congr lam tagUWord x2
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => ((reads_tagUWord m) i hi).mono hk _ _ hag)
      (fun i hi => (hx2 i hi).mono hk _ _ hag))) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (toRns_safe hp2.1) fun _ hm2 x3R hx3R => ?_
  have h12 := le_trans hm1 hm2
  refine Safe.bind (fastToRnsSkip31_safe (readsW_mono hp2.2 hm2)) fun _ hm3 k2R hk2R => ?_
  have h13 := le_trans h12 hm3
  have h23 := le_trans hm2 hm3
  refine Safe.bind (wordSquareOriginK2_safe lamR x2R x3R k2R lam p2.2
    (rnsReads_mono h13 hlamR) (rnsReads_mono h13 hx2R)
    (rnsReads_mono hm3 hx3R) hk2R (readsW_mono hlam h13) (readsW_mono hp2.2 h23)) fun _ hm4 _ _ => ?_
  exact Safe.pure (p2.1, x3R) (fun _ hk =>
    ⟨readsW_mono hp2.1 (le_trans (le_trans h23 hm4) hk),
     rnsReads_mono (le_trans (le_trans hm3 hm4) hk) hx3R⟩)

theorem highX3Origin_sound (env : Environment K) (lam x2 : Word 254) (lamR x2R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx2R : RnsRepresents env x2R (wordVal env x2)) :
    soundJudge env (highX3Origin lam x2 lamR x2R) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - (wordVal env tagUWord : Fq) - (wordVal env x2 : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold highX3Origin
  refine soundJudge.bind (witnessPair508_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (fastToRnsSkip31_sound env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  have hstep : soundJudge env (wordSquareOriginK2 lamR x2R x3R k2R lam p2.2)
      (fun _ => (wordVal env lam : ℤ) * wordVal env lam -
        ((wordVal env tagUWord : ℤ) + (wordVal env x2 + wordVal env p2.1)) -
        (q : ℤ) * wordVal env p2.2 + 4 * (q : ℤ) = 0) := by
    apply wordSquareOriginK2_sound_skip
    · exact rnsRepresents_skip 31 env hlamR
    · exact rnsRepresents_skip 31 env hx2R
    · exact rnsRepresents_skip 31 env hx3R
    · exact hk2R
  refine soundJudge.bind hstep fun _ heq => ?_
  refine soundJudge.pure (p2.1, x3R) ⟨?_, hx3R⟩
  have htw : (wordVal env tagUWord : ℤ) = (tagUVal : ℤ) := by rw [tagUWord_val]
  rw [htw] at heq
  have hfq : (wordVal env p2.1 : Fq) = (wordVal env lam : Fq) ^ 2 - (tagUVal : Fq) - (wordVal env x2 : Fq) :=
    fq_of_Z_origin heq
  rw [show (wordVal env tagUWord : Fq) = (tagUVal : Fq) from by rw [tagUWord_val]]
  exact hfq

theorem highX3Origin_complete (env : ProverEnvironment K) (lam x2 : Word 254) (lamR x2R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx2 : wordVal env.toEnvironment x2 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx2R : RnsRepresents env.toEnvironment x2R (wordVal env.toEnvironment x2)) :
    completeJudge env (highX3Origin lam x2 lamR x2R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - (wordVal env.toEnvironment tagUWord : Fq) - (wordVal env.toEnvironment x2 : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold highX3Origin
  have hx1 : wordVal env.toEnvironment tagUWord < q := by rw [tagUWord_val]; exact tagUVal_lt_q
  have hspec := weierX3Raw_spec hlam hx1 hx2
  have hquot := weierX3Raw_quotient_lt254 hlam hx1 hx2
  have heval := eval_weierX3IR508 lam tagUWord x2 env
  rcases hraw : weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment tagUWord)
    (wordVal env.toEnvironment x2) with ⟨vx3, vk2⟩
  rw [hraw] at hspec hquot
  dsimp only at hspec hquot
  have heval' : (weierX3IR508 lam tagUWord x2).eval env = pairBitsVec508 vx3 vk2 := by
    rw [heval]; unfold weierX3Value508
    have hraw' := hraw; unfold weierX3Raw at hraw'; dsimp only at hraw'
    rcases Prod.mk.inj hraw' with ⟨h1, h2⟩; rw [h1, h2]
  clear heval; rename' heval' => heval
  refine completeJudge.bind (witnessPair508_complete env _ (lt_trans hspec.1 q_lt_2_254) hquot heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment tagUWord + wordVal env.toEnvironment x2 := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment tagUWord : ℤ) +
        ((wordVal env.toEnvironment x2 : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    have hgen : ∀ a b c d e f : ℕ, a * a + 4 * f = e * f + d + b + c →
        (a : ℤ) * a - (b + (c + d)) - f * e + 4 * f = 0 := by
      intro a b c d e f h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (fastToRnsSkip31_complete env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  have hstep : completeJudge env (wordSquareOriginK2 lamR x2R x3R k2R lam p2.2) (fun _ => True) := by
    apply wordSquareOriginK2_complete_skip env lamR x2R x3R k2R lam x2 p2.1 p2.2
    · exact rnsRepresents_skip 31 env.toEnvironment hlamR
    · exact rnsRepresents_skip 31 env.toEnvironment hx2R
    · exact rnsRepresents_skip 31 env.toEnvironment hx3R
    · exact hk2R
    · exact heqZ
  refine completeJudge.bind hstep fun _ _ => ?_
  refine completeJudge.pure (p2.1, x3R) ⟨hx3lt, ?_, hx3R⟩
  have heqZ' := heqZ
  rw [show (wordVal env.toEnvironment tagUWord : ℤ) = (tagUVal : ℤ) by rw [tagUWord_val]] at heqZ'
  have hfq : (wordVal env.toEnvironment p2.1 : Fq) =
      (wordVal env.toEnvironment lam : Fq) ^ 2 - (tagUVal : Fq) - (wordVal env.toEnvironment x2 : Fq) :=
    fq_of_Z_origin (lam := wordVal env.toEnvironment lam) (x2 := wordVal env.toEnvironment x2)
      (x3 := wordVal env.toEnvironment p2.1) (k2 := wordVal env.toEnvironment p2.2) heqZ'
  rw [show (wordVal env.toEnvironment tagUWord : Fq) = (tagUVal : Fq) from by rw [tagUWord_val]]
  exact hfq


theorem rnsSubLeftConst_tagU_cost (a : RnsVal) :
    CostIs (rnsSubLeftConstOpt tagUVal a) ⟨548, 548⟩ :=
  rnsSubLeftConstOpt_tagU_cost a

theorem rnsSubLeftConst_tagU_elab (a : RnsVal) :
    ElabSpec (rnsSubLeftConstOpt tagUVal a) 548 :=
  rnsSubLeftConstOpt_tagU_elab a

private theorem mul_word254_lt {a b : ℕ} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    (a : ℤ) * (b : ℤ) < (2 ^ 508 : ℤ) := by
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hb
  calc (a : ℤ) * (b : ℤ)
      ≤ (a : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hbZ) (Nat.cast_nonneg a)
    _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right haZ (by positivity)
    _ = (2 ^ (254 + 254) : ℤ) := (pow_add (2 : ℤ) 254 254).symm

private theorem y3Sub_abs_bound {lam x1 x3 y1 y3 k3 : ℕ}
    (hlam : lam < 2 ^ 254) (hx1 : x1 < 2 ^ 254) (hx3 : x3 < 2 ^ 254)
    (hy1 : y1 < 2 ^ 254) (hy3 : y3 < 2 ^ 254)
    (hg : 2^251 ≤ k3 ∧ k3 < 15*2^251) :
    2 * |((lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ))) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  set B : ℤ := 2 ^ 508
  set T : ℤ := 2 ^ 254
  set P : ℤ := 2 ^ 251
  set qP : ℤ := (q : ℤ) * P
  set a : ℤ := (lam : ℤ) * (x1 : ℤ)
  set b : ℤ := (lam : ℤ) * (x3 : ℤ)
  set kq : ℤ := (q : ℤ) * (k3 : ℤ)
  set yb : ℤ := (y3Bias : ℤ)
  set ys : ℤ := (y1 : ℤ) + (y3 : ℤ)
  set E : ℤ := (a - b) - ys - kq + yb
  have ha : a < B := by dsimp [a, B]; exact mul_word254_lt hlam hx1
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb : b < B := by dsimp [b, B]; exact mul_word254_lt hlam hx3
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hy1' : (y1 : ℤ) < T := by dsimp [T]; exact_mod_cast hy1
  have hy3' : (y3 : ℤ) < T := by dsimp [T]; exact_mod_cast hy3
  have hys0 : 0 ≤ ys := by dsimp [ys]; positivity
  have hyslt : ys < 2*T := by dsimp [ys]; linarith
  have hklo : P ≤ (k3 : ℤ) := by
    have h := Int.ofNat_le.mpr hg.1
    have hc : ((2^251 : ℕ) : ℤ) = P := by unfold P; norm_num
    rwa [hc] at h
  have hkhi : (k3 : ℤ) < 15*P := by
    have h := Int.ofNat_lt.mpr hg.2
    have hc : ((15*2^251 : ℕ) : ℤ) = 15*P := by unfold P; push_cast
    rwa [hc] at h
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg _
  have hkqlo : qP ≤ kq := by
    dsimp [kq, qP]; exact mul_le_mul_of_nonneg_left hklo hq0
  have hkqhi : kq < 15*qP := by
    dsimp [kq, qP]; exact mul_lt_mul_of_pos_left hkhi (by exact_mod_cast q_pos)
  have hybeq : yb = 8*qP := by
    dsimp [yb, qP, P]
    unfold y3Bias
    push_cast
  have hE : |E| < B + 2*T + 7*qP := by
    rw [abs_lt]
    constructor
    · have h1 : -B - 2*T - 7*qP < E := by
        dsimp only [E]; linarith only [ha0, hb, hyslt, hkqhi, hybeq]
      linarith
    · have h2 : E < B + 2*T + 7*qP := by
        dsimp only [E]; linarith only [ha, hb0, hys0, hkqlo, hybeq]
      linarith
  have hnum : 5 * (2 * (B + 2*T + 7*qP)) < 17 * B := by
    unfold qP; unfold P; unfold B T; decide
  have hL : 17 * B < 5 * (rnsLimitTrunc 30 : ℤ) := by
    unfold B; exact_mod_cast rnsLimitTrunc30_gt_17_5
  have h2E : 2 * |E| < 2 * (B + 2*T + 7*qP) := by linarith
  have hfinal : 2 * |E| < (rnsLimitTrunc 30 : ℤ) := by linarith
  have hconv : E = (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ) := by
    have hEdef : E = a - b - ys - kq + yb := rfl
    rw [hEdef]
    dsimp only [a, b, ys, kq, yb]
    ring
  rwa [hconv] at hfinal


private theorem k3_range {lam x1 x3 y1 y3 k3 : ℕ}
    (hlam : lam < q) (hx1 : x1 < q) (hx3 : x3 < q) (hy1 : y1 < q) (hy3 : y3 < q)
    (heq : (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ) = 0) :
    2^251 ≤ k3 ∧ k3 < 15*2^251 := by
  set Q : ℤ := (q : ℤ)
  set P : ℤ := 2^251
  have hQpos : 0 < Q := by unfold Q; exact_mod_cast q_pos
  have hQle : Q ≤ 7*P := by unfold Q P; decide
  have hpow : (2 : ℤ)^254 = 8*P := by unfold P; norm_num
  have hyb : (y3Bias : ℤ) = Q * 2^254 := by unfold y3Bias Q; push_cast
  have hqk : Q * (k3 : ℤ) = (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) + Q * 2^254 - ((y1 : ℤ) + (y3 : ℤ)) := by
    linarith only [heq, hyb]
  have hl : (lam : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hlam
  have hx1' : (x1 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hx1
  have hx3' : (x3 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hx3
  have hy1' : (y1 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hy1
  have hy3' : (y3 : ℤ) < Q := by unfold Q; exact Int.ofNat_lt.mpr hy3
  have hl0 : 0 ≤ (lam : ℤ) := Int.natCast_nonneg _
  have hx10 : 0 ≤ (x1 : ℤ) := Int.natCast_nonneg _
  have hx30 : 0 ≤ (x3 : ℤ) := Int.natCast_nonneg _
  have hy10 : 0 ≤ (y1 : ℤ) := Int.natCast_nonneg _
  have hy30 : 0 ≤ (y3 : ℤ) := Int.natCast_nonneg _
  have hlamle : (lam : ℤ) ≤ Q - 1 := by linarith
  have hx1le : (x1 : ℤ) ≤ Q - 1 := by linarith
  have hx3le : (x3 : ℤ) ≤ Q - 1 := by linarith
  have hy1le : (y1 : ℤ) ≤ Q - 1 := by linarith
  have hy3le : (y3 : ℤ) ≤ Q - 1 := by linarith
  have hdlo : -(Q - 1) ≤ (x1 : ℤ) - (x3 : ℤ) := by linarith
  have hdhi : (x1 : ℤ) - (x3 : ℤ) ≤ Q - 1 := by linarith
  have hprodlo : -(Q - 1)^2 ≤ (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) := by nlinarith [hl0, hlamle, hdlo, hdhi]
  have hprodhi : (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) ≤ (Q - 1)^2 := by nlinarith [hl0, hlamle, hdlo, hdhi]
  have hyslo : 0 ≤ (y1 : ℤ) + (y3 : ℤ) := by linarith
  have hyshi : (y1 : ℤ) + (y3 : ℤ) ≤ 2 * (Q - 1) := by linarith
  have hQ0 : 0 ≤ Q := le_of_lt hQpos
  have hQ2 : Q^2 ≤ 7 * P * Q := by nlinarith [hQle, hQ0]
  have hlo : Q * P ≤ Q * (k3 : ℤ) := by
    have h1 : Q * (k3 : ℤ) ≥ -(Q - 1)^2 + Q * 2^254 - 2 * (Q - 1) := by linarith [hqk, hprodlo, hyshi]
    have h2 : -(Q - 1)^2 + Q * 2^254 - 2 * (Q - 1) = Q * 2^254 - Q^2 + 1 := by ring
    have h3 : Q * 2^254 = 8 * P * Q := by linarith [hpow]
    linarith [h1, h2, h3, hQ2]
  have hhi : Q * (k3 : ℤ) < Q * (15 * P) := by
    have h1 : Q * (k3 : ℤ) ≤ (Q - 1)^2 + Q * 2^254 := by linarith [hqk, hprodhi, hyslo]
    have h2 : (Q - 1)^2 + Q * 2^254 = Q^2 - 2*Q + 1 + Q * 2^254 := by ring
    have h3 : Q * 2^254 = 8 * P * Q := by linarith [hpow]
    have h4 : Q^2 - 2*Q + 1 + Q * 2^254 < Q * (15 * P) := by nlinarith [h1, h2, h3, hQ2, hQpos]
    linarith [h1, h4]
  constructor
  · have h := Int.le_of_mul_le_mul_left hlo hQpos
    have hP : P = (2^251 : ℤ) := rfl
    rw [hP] at h
    exact Int.ofNat_le.mp h
  · have h := Int.lt_of_mul_lt_mul_left hhi (le_of_lt hQpos)
    have hP : P = (2^251 : ℤ) := rfl
    rw [hP] at h
    have hR : (15 : ℤ) * (2^251 : ℤ) = ((15*2^251 : ℕ) : ℤ) := by norm_num
    rw [hR] at h
    exact Int.ofNat_lt.mp h


private theorem k3_guard_cond (E : Environment K) (lam x1 x3 y1 y3 : Word 254) (k3 : Word 255)
    (hlam : wordVal E lam < q) (hx1 : wordVal E x1 < q) (hx3 : wordVal E x3 < q)
    (hy1 : wordVal E y1 < q) (hy3 : wordVal E y3 < q)
    (heq : (wordVal E lam : ℤ) * ((wordVal E x1 : ℤ) - (wordVal E x3 : ℤ)) -
      ((wordVal E y1 : ℤ) + (wordVal E y3 : ℤ)) -
      (q : ℤ) * (wordVal E k3 : ℤ) + (y3Bias : ℤ) = 0) :
    ¬ ((k3.get ⟨251, by decide⟩).eval E = (k3.get ⟨252, by decide⟩).eval E ∧
      (k3.get ⟨252, by decide⟩).eval E = (k3.get ⟨253, by decide⟩).eval E ∧
      (k3.get ⟨253, by decide⟩).eval E = (k3.get ⟨254, by decide⟩).eval E) :=
  (DeferredGuard.word_guard255_top_iff E k3).mpr
    (k3_range hlam hx1 hx3 hy1 hy3 heq)


private theorem y3Sub_fq_of_Z {lam x1 x3 y1 y3 k3 : ℕ}
    (h : (lam : ℤ) * ((x1 : ℤ) - (x3 : ℤ)) - ((y1 : ℤ) + (y3 : ℤ)) -
      (q : ℤ) * (k3 : ℤ) + (y3Bias : ℤ) = 0) :
    (y3 : Fq) = (lam : Fq) * ((x1 : Fq) - (x3 : Fq)) - (y1 : Fq) := by
  have hq0 : ((q : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
  have hyb0 : ((y3Bias : ℤ) : Fq) = 0 := by
    unfold y3Bias; rw [Int.natCast_mul, Int.cast_mul, hq0, zero_mul]
  have hc := congrArg (Int.cast : ℤ → Fq) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    hyb0, hq0, zero_mul, sub_zero, add_zero] at hc
  linear_combination -hc


def montY3StepRnsSubRetOrigin (lam x3 : Word 254) (lamR x3R : RnsVal) :
    Circuit K (Word 254 × RnsVal) := do
  let dx3R ← rnsSubLeftConstOpt tagUVal x3R
  let (y3, k3) ← witnessPair509 (montY3SubIR lam tagUWord x3 tagVWord)
  DeferredGuard.guard (k3.get ⟨251, by decide⟩) (k3.get ⟨252, by decide⟩) (k3.get ⟨253, by decide⟩) (k3.get ⟨254, by decide⟩)
  let y3R ← toRns y3
  let k3R ← toRns k3
  rnsAssertQuadLinZeroP2 (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R q ((y3Bias : ℤ) - (tagVVal : ℤ))
  assertLtQ y3
  pure (y3, y3R)

def montY3StepRnsSubRetOriginCost : Count :=
  (⟨548, 548⟩ : Count) + ⟨509, 0⟩ + ⟨1, 2⟩ + toRnsCost 254 + toRnsCost 255 +
  rnsAssertQuadLinZeroP2Cost 30 .mul 0 1 q ((y3Bias : ℤ) - (tagVVal : ℤ)) + ⟨253, 254⟩

def montY3StepRnsSubRetOriginElab : ℕ :=
  548 + 509 + 1 + toRnsElab 254 + toRnsElab 255 +
  rnsAssertQuadLinZeroP2Elab 30 .mul 0 1 q ((y3Bias : ℤ) - (tagVVal : ℤ)) + 253

theorem montY3StepRnsSubRetOrigin_cost (lam x3 : Word 254) (lamR x3R : RnsVal) :
    CostIs (montY3StepRnsSubRetOrigin lam x3 lamR x3R) montY3StepRnsSubRetOriginCost := by
  unfold montY3StepRnsSubRetOrigin montY3StepRnsSubRetOriginCost
  refine costIs_eq (CostIs.bind (rnsSubLeftConst_tagU_cost x3R) fun dx3R =>
    CostIs.bind (witnessPair509_cost _) fun p3 =>
    CostIs.bind (DeferredGuard.guard_cost _ _ _ _) fun _ =>
    CostIs.bind (toRns_cost p3.1) fun y3R =>
    CostIs.bind (toRns_cost p3.2) fun k3R =>
    CostIs.bind (costIs_eq (c₂ := rnsAssertQuadLinZeroP2Cost 30 .mul 0 1 q ((y3Bias : ℤ) - (tagVVal : ℤ))) (rnsAssertQuadLinZeroP2_cost (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R q ((y3Bias : ℤ) - (tagVVal : ℤ))) rfl) fun _ =>
    CostIs.bind (assertLtQ_cost p3.1) fun _ => CostIs.pure _) ?_
  simp only [count_add_assoc, count_add_zero, count_add_assoc]

theorem montY3StepRnsSubRetOrigin_elab (lam x3 : Word 254) (lamR x3R : RnsVal) :
    ElabSpec (montY3StepRnsSubRetOrigin lam x3 lamR x3R) montY3StepRnsSubRetOriginElab := by
  unfold montY3StepRnsSubRetOrigin montY3StepRnsSubRetOriginElab
  exact (ElabSpec.bind (rnsSubLeftConst_tagU_elab x3R) fun dx3R =>
    ElabSpec.bind (witnessPair509_elab _) fun p3 =>
    ElabSpec.bind (DeferredGuard.guard_elab _ _ _ _) fun _ =>
    ElabSpec.bind (toRns_elab p3.1) fun y3R =>
    ElabSpec.bind (toRns_elab p3.2) fun k3R =>
    ElabSpec.bind (ElabSpec.eq (l₂ := rnsAssertQuadLinZeroP2Elab 30 .mul 0 1 q ((y3Bias : ℤ) - (tagVVal : ℤ))) (rnsAssertQuadLinZeroP2_elab (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R q ((y3Bias : ℤ) - (tagVVal : ℤ))) rfl) fun _ =>
    ElabSpec.bind (assertLtQ_elab p3.1) fun _ => ElabSpec.pure _).eq (by omega)

theorem montY3StepRnsSubRetOrigin_checked {aff : Prop} (lam x3 : Word 254) (lamR x3R : RnsVal)
    (hlamR : aff → RnsAffine lamR) (hx3R : aff → RnsAffine x3R) :
    Checked aff (montY3StepRnsSubRetOrigin lam x3 lamR x3R) (fun r => GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold montY3StepRnsSubRetOrigin
  refine Checked.bind (rnsSubLeftConstOpt_checked tagUVal hx3R) fun dx3R hdx3R =>
  Checked.bind (witnessPair509_checked _ (isIR_montY3SubIR lam tagUWord x3 tagVWord)) fun p3 hp3 =>
  Checked.bind (DeferredGuard.guard_checked _ _ _ _
    (fun h => (hp3 h).2 251 (by decide)) (fun h => (hp3 h).2 252 (by decide))
    (fun h => (hp3 h).2 253 (by decide)) (fun h => (hp3 h).2 254 (by decide))) fun _ _ =>
  Checked.bind (toRns_checked (fun h => (hp3 h).1)) fun y3R hy3R =>
  Checked.bind (toRns_checked (fun h => (hp3 h).2)) fun k3R hk3R =>
  Checked.bind (rnsAssertQuadLinZeroP2_checked (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R q ((y3Bias : ℤ) - (tagVVal : ℤ))
    (fun h => ⟨hlamR h, hdx3R h⟩) (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact hy3R h) hk3R) fun _ _ =>
  Checked.bind (assertLtQ_checked p3.1 (fun h => (hp3 h).1)) fun _ _ =>
  Checked.pure (p3.1, y3R) (fun h => ⟨(hp3 h).1, hy3R h⟩)

theorem montY3StepRnsSubRetOrigin_safe {m : ℕ} (lam x3 : Word 254) (lamR x3R : RnsVal)
    (hlam : ReadsW m lam) (hx3 : ReadsW m x3) (hlamR : RnsReads m lamR) (hx3R : RnsReads m x3R) :
    Safe m (montY3StepRnsSubRetOrigin lam x3 lamR x3R) (fun k r => ReadsW k r.1 ∧ RnsReads k r.2) := by
  unfold montY3StepRnsSubRetOrigin
  refine Safe.bind (rnsSubLeftConstOpt_safe tagUVal hx3R) fun _ hm1 dx3R hdx3R =>
  Safe.bind (witnessPair509_safe (montY3SubIR lam tagUWord x3 tagVWord) (fun k hk _ _ hag =>
    eval_montY3SubIR_congr lam tagUWord x3 tagVWord
      (fun i hi => (hlam i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => ((reads_tagUWord m) i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => (hx3 i hi).mono (le_trans hm1 hk) _ _ hag)
      (fun i hi => ((reads_tagVWord m) i hi).mono (le_trans hm1 hk) _ _ hag))) fun _ hm2 p3 hp3 =>
  Safe.bind (DeferredGuard.guard_safe _ _ _ _
    (hp3.2 251 (by decide)) (hp3.2 252 (by decide))
    (hp3.2 253 (by decide)) (hp3.2 254 (by decide))) fun _ hm2g _ _ =>
  have h2g := le_trans hm2 hm2g
  Safe.bind (toRns_safe (readsW_mono hp3.1 hm2g)) fun _ hm3 y3R hy3R =>
  have h23 := le_trans h2g hm3
  have h13 := le_trans hm1 h23
  Safe.bind (toRns_safe (readsW_mono (readsW_mono hp3.2 hm2g) hm3)) fun _ hm4 k3R hk3R =>
  have h24 := le_trans h23 hm4
  have h34 := le_trans hm2g (le_trans hm3 hm4)
  have h14 := le_trans hm1 h24
  Safe.bind (rnsAssertQuadLinZeroP2_safe (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R q ((y3Bias : ℤ) - (tagVVal : ℤ))
    ⟨rnsReads_mono h14 hlamR, rnsReads_mono h24 hdx3R⟩ (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact rnsReads_mono hm4 hy3R) hk3R) fun _ hm5 _ _ =>
  Safe.bind (assertLtQ_safe p3.1 (readsW_mono hp3.1 (le_trans h34 hm5))) fun _ hm6 _ _ =>
  Safe.pure (p3.1, y3R) (fun _ hk =>
    ⟨readsW_mono hp3.1 (le_trans (le_trans h34 hm5) (le_trans hm6 hk)),
     rnsReads_mono (le_trans (le_trans hm4 hm5) (le_trans hm6 hk)) hy3R⟩)

theorem montY3StepRnsSubRetOrigin_sound (env : Environment K) (lam x3 : Word 254) (lamR x3R : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hx3R : RnsRepresents env x3R (wordVal env x3)) :
    soundJudge env (montY3StepRnsSubRetOrigin lam x3 lamR x3R) (fun r =>
      wordVal env r.1 < q ∧
      (wordVal env r.1 : Fq) =
        (wordVal env lam : Fq) * ((wordVal env tagUWord : Fq) - (wordVal env x3 : Fq)) - (wordVal env tagVWord : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold montY3StepRnsSubRetOrigin
  have hx1val : wordVal env tagUWord = tagUVal := tagUWord_val env
  have hy1val : wordVal env tagVWord = tagVVal := tagVWord_val env
  refine soundJudge.bind (rnsSubLeftConstOpt_tagU_sound env x3R (wordVal env x3) hx3R) fun dx3R hdx3R => ?_
  refine soundJudge.bind (witnessPair509_sound env _) fun p3 _ => ?_
  refine soundJudge.bind (DeferredGuard.guard_sound env (p3.2.get ⟨251, by decide⟩) (p3.2.get ⟨252, by decide⟩)
    (p3.2.get ⟨253, by decide⟩) (p3.2.get ⟨254, by decide⟩)) fun _ hg => ?_
  have hg' := (DeferredGuard.word_guard255_top_iff env p3.2).mp hg
  refine soundJudge.bind (toRns_sound env pow2W_le_254 p3.1) fun y3R hy3R => ?_
  refine soundJudge.bind (toRns_sound env pow2W_le_255 p3.2) fun k3R hk3R => ?_
  have habs : 2 * |(wordVal env lam : ℤ) * ((tagUVal : ℤ) - (wordVal env x3 : ℤ)) -
      ((tagVVal : ℤ) + (wordVal env p3.1 : ℤ)) -
      (q : ℤ) * (wordVal env p3.2 : ℤ) + (y3Bias : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
    have h := y3Sub_abs_bound (wordVal_lt env lam) (wordVal_lt env tagUWord) (wordVal_lt env x3)
      (wordVal_lt env tagVWord) (wordVal_lt env p3.1) hg'
    rw [hx1val, hy1val] at h
    convert h using 1 <;> ring
  refine soundJudge.bind (rnsAssertQuadLinZeroP2_sound env (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R
    q ((y3Bias : ℤ) - (tagVVal : ℤ))
    ((wordVal env lam : ℤ) * ((tagUVal : ℤ) - (wordVal env x3 : ℤ)))
    (wordVal env p3.2 : ℤ) [] [(wordVal env p3.1 : ℤ)]
    ⟨_, _, hlamR, hdx3R, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hy3R List.Forall₂.nil)
    hk3R (by
      have hEeq : (wordVal env lam : ℤ) * ((tagUVal : ℤ) - (wordVal env x3 : ℤ)) -
          (wordVal env p3.1 : ℤ) - (q : ℤ) * (wordVal env p3.2 : ℤ) + ((y3Bias : ℤ) - (tagVVal : ℤ)) =
          (wordVal env lam : ℤ) * ((tagUVal : ℤ) - (wordVal env x3 : ℤ)) -
          ((tagVVal : ℤ) + (wordVal env p3.1 : ℤ)) -
          (q : ℤ) * (wordVal env p3.2 : ℤ) + (y3Bias : ℤ) := by ring
      simp only [List.sum_nil, List.sum_cons, add_zero]
      rw [hEeq]; exact habs)) fun _ heq3 => ?_
  refine soundJudge.bind (assertLtQ_sound env p3.1) fun _ hy3lt => ?_
  refine soundJudge.pure (p3.1, y3R) ⟨hy3lt, ?_, hy3R⟩
  have hx1z : (wordVal env tagUWord : ℤ) = (tagUVal : ℤ) := by rw [tagUWord_val]
  have hy1z : (wordVal env tagVWord : ℤ) = (tagVVal : ℤ) := by rw [tagVWord_val]
  have heq' : (wordVal env lam : ℤ) * ((wordVal env tagUWord : ℤ) - (wordVal env x3 : ℤ)) -
      ((wordVal env tagVWord : ℤ) + (wordVal env p3.1 : ℤ)) -
      (q : ℤ) * (wordVal env p3.2 : ℤ) + (y3Bias : ℤ) = 0 := by
    have h := heq3
    rw [← hx1z, ← hy1z] at h
    simp only [List.sum_nil, List.sum_cons, add_zero] at h
    linear_combination h
  exact y3Sub_fq_of_Z heq'

theorem montY3StepRnsSubRetOrigin_complete (env : ProverEnvironment K) (lam x3 : Word 254) (lamR x3R : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q)
    (hx3 : wordVal env.toEnvironment x3 < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hx3R : RnsRepresents env.toEnvironment x3R (wordVal env.toEnvironment x3)) :
    completeJudge env (montY3StepRnsSubRetOrigin lam x3 lamR x3R) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) * ((wordVal env.toEnvironment tagUWord : Fq) - (wordVal env.toEnvironment x3 : Fq)) - (wordVal env.toEnvironment tagVWord : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold montY3StepRnsSubRetOrigin
  have hx1 : wordVal env.toEnvironment tagUWord < q := by rw [tagUWord_val]; exact tagUVal_lt_q
  have hy1 : wordVal env.toEnvironment tagVWord < q := by rw [tagVWord_val]; exact tagVVal_lt_q
  refine completeJudge.bind (rnsSubLeftConstOpt_tagU_complete env x3R (wordVal env.toEnvironment x3) hx3R) fun dx3R hdx3R => ?_
  have hspec := montY3SubRaw_spec hlam hx1 hx3 hy1
  have heval := eval_montY3SubIR lam tagUWord x3 tagVWord env
  unfold montY3SubValue at heval
  rcases hraw : montY3SubRaw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment tagUWord)
    (wordVal env.toEnvironment x3) (wordVal env.toEnvironment tagVWord) with ⟨vy3, vk3⟩
  rw [hraw] at hspec heval
  dsimp only at hspec heval
  refine completeJudge.bind (witnessPair509_complete env _ (lt_trans hspec.1 q_lt_2_254) hspec.2.1 heval) fun p3 hp3 => ?_
  have hy3lt : wordVal env.toEnvironment p3.1 < q := by rw [hp3.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment tagUWord + y3Bias =
      wordVal env.toEnvironment lam * wordVal env.toEnvironment x3 +
      wordVal env.toEnvironment tagVWord + wordVal env.toEnvironment p3.2 * q +
      wordVal env.toEnvironment p3.1 := by
    rw [hp3.1, hp3.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) *
      ((tagUVal : ℤ) - (wordVal env.toEnvironment x3 : ℤ)) -
      ((tagVVal : ℤ) + (wordVal env.toEnvironment p3.1 : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment p3.2 : ℤ) + (y3Bias : ℤ) = 0 := by
    have hgen : ∀ a b c d e f g h : ℕ, a * b + h = a * c + d + f * g + e →
        (a : ℤ) * ((b : ℤ) - c) - (d + e) - g * f + h = 0 := by
      intro a b c d e f g h hyp; zify at hyp; linarith only [hyp]
    have h := hgen _ _ _ _ _ _ _ _ hnat
    rw [tagUWord_val, tagVWord_val] at h
    linarith only [h]
  have hguard : (wordVal env.toEnvironment lam : ℤ) * ((wordVal env.toEnvironment tagUWord : ℤ) - (wordVal env.toEnvironment x3 : ℤ)) -
      ((wordVal env.toEnvironment tagVWord : ℤ) + (wordVal env.toEnvironment p3.1 : ℤ)) -
      (q : ℤ) * (wordVal env.toEnvironment p3.2 : ℤ) + (y3Bias : ℤ) = 0 := by
    have h := heqZ
    rw [← tagUWord_val env.toEnvironment, ← tagVWord_val env.toEnvironment] at h
    exact h
  refine completeJudge.bind (DeferredGuard.guard_complete env (p3.2.get ⟨251, by decide⟩) (p3.2.get ⟨252, by decide⟩)
    (p3.2.get ⟨253, by decide⟩) (p3.2.get ⟨254, by decide⟩)
    (k3_guard_cond env.toEnvironment lam tagUWord x3 tagVWord p3.1 p3.2 hlam hx1 hx3 hy1 hy3lt hguard)) fun _ _ => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_254 p3.1) fun y3R hy3R => ?_
  refine completeJudge.bind (toRns_complete env pow2W_le_255 p3.2) fun k3R hk3R => ?_
  refine completeJudge.bind (rnsAssertQuadLinZeroP2_complete env (pw := 30) (by decide) (by simp [pow2W]) (.mul lamR dx3R) [] [y3R] k3R
    q ((y3Bias : ℤ) - (tagVVal : ℤ))
    ((wordVal env.toEnvironment lam : ℤ) * ((tagUVal : ℤ) - (wordVal env.toEnvironment x3 : ℤ)))
    (wordVal env.toEnvironment p3.2 : ℤ) [] [(wordVal env.toEnvironment p3.1 : ℤ)]
    ⟨_, _, hlamR, hdx3R, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hy3R List.Forall₂.nil)
    hk3R (by
      have hEeq : (wordVal env.toEnvironment lam : ℤ) * ((tagUVal : ℤ) - (wordVal env.toEnvironment x3 : ℤ)) -
          (wordVal env.toEnvironment p3.1 : ℤ) - (q : ℤ) * (wordVal env.toEnvironment p3.2 : ℤ) + ((y3Bias : ℤ) - (tagVVal : ℤ)) =
          (wordVal env.toEnvironment lam : ℤ) * ((tagUVal : ℤ) - (wordVal env.toEnvironment x3 : ℤ)) -
          ((tagVVal : ℤ) + (wordVal env.toEnvironment p3.1 : ℤ)) -
          (q : ℤ) * (wordVal env.toEnvironment p3.2 : ℤ) + (y3Bias : ℤ) := by ring
      simp only [List.sum_nil, List.sum_cons, add_zero]
      rw [hEeq]; exact heqZ)) fun _ _ => ?_
  refine completeJudge.bind (assertLtQ_complete env p3.1 hy3lt) fun _ _ => ?_
  refine completeJudge.pure (p3.1, y3R) ⟨hy3lt, ?_, hy3R⟩
  exact y3Sub_fq_of_Z hguard

end GF2BatchTileTree
