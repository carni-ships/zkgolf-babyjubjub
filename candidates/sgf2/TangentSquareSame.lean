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
import Solution.BabyJubJubScalarMulGF2.ColumnInterface
import Solution.BabyJubJubScalarMulGF2.PrunedNamespaces
import Solution.BabyJubJubScalarMulGF2.SquareCircuitBridge
import Solution.BabyJubJubScalarMulGF2.SquareConcrete
import Solution.BabyJubJubScalarMulGF2.SquareCost
import Solution.BabyJubJubScalarMulGF2.SquareCostEval
import Solution.BabyJubJubScalarMulGF2.SquareError
import Solution.BabyJubJubScalarMulGF2.SquareNoWrap
import Solution.BabyJubJubScalarMulGF2.TangentMul2Skip
import Solution.BabyJubJubScalarMulGF2.TangentSquareBridge
import Solution.BabyJubJubScalarMulGF2.TangentSquareLow2
import Solution.BabyJubJubScalarMulGF2.TangentSquareSkip
import Solution.BabyJubJubScalarMulGF2.TangentSquareWindowNZ

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

private theorem squarePrefix_no31_2 : ∀ w ∈ squarePairPrefix, w ≠ 31 := by
  intro w hw
  simp only [squarePairPrefix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## Two-negative pair assertion for the retained square -/

def retainedSquarePair2 {ws : List ℕ} (hws : AllPos ws)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ) : Circuit K Unit := do
  assertPairQuadLinZero hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws f] (pairPrefix ws k) q bias
  assertMersQuadLinZero (by decide) (some (pairLastM ws a, none)) []
    [pairLastM ws d, pairLastM ws f] (pairLastM ws k) q bias

def retainedSquarePair2Cost (ws : List ℕ) (q : ℕ) (bias : ℤ) : Count :=
  assertPairQuadLinZeroCost ws .sqr 0 2 q bias + assertMersQuadLinZeroCost 31 .sqr 0 2 q bias

def retainedSquarePair2Elab (ws : List ℕ) (q : ℕ) (bias : ℤ) : ℕ :=
  assertPairQuadLinZeroElab ws .sqr 0 2 q bias + assertMersQuadLinZeroElab 31 .sqr 0 2 q bias

theorem retainedSquarePair2_cost {ws : List ℕ} (hws : AllPos ws)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ) :
    CostIs (retainedSquarePair2 hws a d f k q bias) (retainedSquarePair2Cost ws q bias) := by
  unfold retainedSquarePair2 retainedSquarePair2Cost
  exact CostIs.bind (assertPairQuadLinZero_cost hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws f] (pairPrefix ws k) q bias) fun _ =>
    assertMersQuadLinZero_cost (by decide) (some (pairLastM ws a, none)) []
      [pairLastM ws d, pairLastM ws f] (pairLastM ws k) q bias

theorem retainedSquarePair2_elab {ws : List ℕ} (hws : AllPos ws)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ) :
    ElabSpec (retainedSquarePair2 hws a d f k q bias) (retainedSquarePair2Elab ws q bias) := by
  unfold retainedSquarePair2 retainedSquarePair2Elab
  exact ElabSpec.bind (assertPairQuadLinZero_elab hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws f] (pairPrefix ws k) q bias) fun _ =>
    assertMersQuadLinZero_elab (by decide) (some (pairLastM ws a, none)) []
      [pairLastM ws d, pairLastM ws f] (pairLastM ws k) q bias

theorem retainedSquarePair2_checked {aff : Prop} {ws : List ℕ} (hws : AllPos ws)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ)
    (ha : aff → PairAffine a) (hd : aff → PairAffine d) (hf : aff → PairAffine f) (hk : aff → PairAffine k) :
    Checked aff (retainedSquarePair2 hws a d f k q bias) (fun _ => True) := by
  unfold retainedSquarePair2
  refine Checked.bind (assertPairQuadLinZero_checked hws _ _ _ _ q bias
    (fun h => pairPrefix_affine ws a (ha h))
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairPrefix_affine ws d (hd h)
      · exact pairPrefix_affine ws f (hf h))
    (fun h => pairPrefix_affine ws k (hk h))) fun _ _ => ?_
  exact assertMersQuadLinZero_checked (by decide) _ _ _ _ q bias
    (fun h => pairLastM_affine ws a (ha h))
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairLastM_affine ws d (hd h)
      · exact pairLastM_affine ws f (hf h))
    (fun h => pairLastM_affine ws k (hk h))

theorem retainedSquarePair2_safe {n : ℕ} {ws : List ℕ} (hws : AllPos ws)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ)
    (ha : PairReads n a) (hd : PairReads n d) (hf : PairReads n f) (hk : PairReads n k) :
    Safe n (retainedSquarePair2 hws a d f k q bias) (fun _ _ => True) := by
  unfold retainedSquarePair2
  refine Safe.bind (assertPairQuadLinZero_safe hws _ _ _ _ q bias
    (pairPrefix_reads n ws a ha)
    (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairPrefix_reads n ws d hd
      · exact pairPrefix_reads n ws f hf)
    (pairPrefix_reads n ws k hk)) fun m hm _ _ => ?_
  exact assertMersQuadLinZero_safe (by decide) _ _ _ _ q bias
    (pairLastM_reads m ws a (pairReads_mono hm ha))
    (fun _ hx => by simp at hx)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact pairLastM_reads m ws d (pairReads_mono hm hd)
      · exact pairLastM_reads m ws f (pairReads_mono hm hf))
    (pairLastM_reads m ws k (pairReads_mono hm hk))

theorem retainedSquarePair2_sound_skip (env : Environment K) {ws : List ℕ} (hws : AllPos ws)
    (hne : ∀ w ∈ ws, w ≠ 31)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias va vd vf vk : ℤ)
    (ha : PairRepresentsSkip 31 env a va) (hd : PairRepresentsSkip 31 env d vd)
    (hf : PairRepresentsSkip 31 env f vf) (hk : PairRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquarePair2 hws a d f k q bias) (fun _ =>
      (∀ m ∈ pairModList ws, (m : ℤ) ∣ va * va - vd - vf - (q : ℤ) * vk + bias) ∧
      (modVal .mers 31 : ℤ) ∣ va * va - vd - vf - (q : ℤ) * vk + bias) := by
  unfold retainedSquarePair2
  refine soundJudge.bind (assertPairQuadLinZero_sound env hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws f] (pairPrefix ws k) q bias
    (va * va) vk [] [vd, vf] ?_ ?_ ?_ (pairPrefix_representsSkip env vk ws k hne hk)) fun _ hp => ?_
  · exact ⟨va, pairPrefix_representsSkip env va ws a hne ha, rfl⟩
  · exact .nil
  · exact .cons (pairPrefix_representsSkip env vd ws d hne hd)
      (.cons (pairPrefix_representsSkip env vf ws f hne hf) .nil)
  refine soundJudge.weaken (assertMersQuadLinZero_sound env (by decide)
    (some (pairLastM ws a, none)) [] [pairLastM ws d, pairLastM ws f]
    (pairLastM ws k) q bias (va * va) vk [] [vd, vf]
    ⟨va, pairLastM_representsSkip env va ws a ha, rfl⟩ .nil
    (.cons (pairLastM_representsSkip env vd ws d hd)
      (.cons (pairLastM_representsSkip env vf ws f hf) .nil))
    (pairLastM_representsSkip env vk ws k hk)) fun _ hm => ?_
  simp only [List.sum_nil, List.sum_cons] at hp hm
  constructor
  · intro m hmem; convert hp m hmem using 1 <;> ring
  · convert hm using 1 <;> ring

theorem retainedSquarePair2_complete_skip (env : ProverEnvironment K) {ws : List ℕ} (hws : AllPos ws)
    (hne : ∀ w ∈ ws, w ≠ 31)
    (a d f k : PairVec (ws ++ [31])) (q : ℕ) (bias va vd vf vk : ℤ)
    (ha : PairRepresentsSkip 31 env.toEnvironment a va)
    (hd : PairRepresentsSkip 31 env.toEnvironment d vd)
    (hf : PairRepresentsSkip 31 env.toEnvironment f vf)
    (hk : PairRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - vd - vf - (q : ℤ) * vk + bias = 0) :
    completeJudge env (retainedSquarePair2 hws a d f k q bias) (fun _ => True) := by
  unfold retainedSquarePair2
  have hz' : va * va + ([] : List ℤ).sum - [vd, vf].sum - (q : ℤ) * vk + bias = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  refine completeJudge.bind (assertPairQuadLinZero_complete env hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws f] (pairPrefix ws k) q bias
    (va * va) vk [] [vd, vf] ?_ ?_ ?_
    (pairPrefix_representsSkip env.toEnvironment vk ws k hne hk) hz') fun _ _ => ?_
  · exact ⟨va, pairPrefix_representsSkip env.toEnvironment va ws a hne ha, rfl⟩
  · exact .nil
  · exact .cons (pairPrefix_representsSkip env.toEnvironment vd ws d hne hd)
      (.cons (pairPrefix_representsSkip env.toEnvironment vf ws f hne hf) .nil)
  exact assertMersQuadLinZero_complete env (by decide)
    (some (pairLastM ws a, none)) [] [pairLastM ws d, pairLastM ws f]
    (pairLastM ws k) q bias (va * va) vk [] [vd, vf]
    ⟨va, pairLastM_representsSkip env.toEnvironment va ws a ha, rfl⟩ .nil
    (.cons (pairLastM_representsSkip env.toEnvironment vd ws d hd)
      (.cons (pairLastM_representsSkip env.toEnvironment vf ws f hf) .nil))
    (pairLastM_representsSkip env.toEnvironment vk ws k hk) hz'

/-! ## Two-negative retained square -/

def retainedSquare2 (a x d2 x3 k : RnsVal) : Circuit K Unit := do
  retainedSquareLow2 a d2 x3 k
  retainedSquarePair2 squarePrefix_pos a.pairs d2.pairs x3.pairs k.pairs q (4 * (q : ℤ))
  assertFermVecQuadLinZero fermWs_pos (.sqr a.ferms) [] [d2.ferms, x3.ferms] k.ferms q (4 * (q : ℤ))

def retainedSquare2Cost : Count := retainedSquareLow2Cost +
  retainedSquarePair2Cost squarePairPrefix q (4 * (q : ℤ)) +
  assertFermVecQuadLinZeroCost fermWs .sqr 0 2 q (4 * (q : ℤ))

def retainedSquare2Elab : ℕ := retainedSquareLow2Elab +
  retainedSquarePair2Elab squarePairPrefix q (4 * (q : ℤ)) +
  assertFermVecQuadLinZeroElab fermWs .sqr 0 2 q (4 * (q : ℤ))

private theorem count_assoc_sq (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

theorem retainedSquare2_cost (a x d2 x3 k : RnsVal) : CostIs (retainedSquare2 a x d2 x3 k) retainedSquare2Cost := by
  unfold retainedSquare2 retainedSquare2Cost
  refine costIs_eq (CostIs.bind (retainedSquareLow2_cost a d2 x3 k) fun _ =>
    CostIs.bind (retainedSquarePair2_cost squarePrefix_pos a.pairs d2.pairs x3.pairs k.pairs q _) fun _ =>
      assertFermVecQuadLinZero_cost fermWs_pos _ _ _ _ q _) ?_
  simp only [count_assoc_sq, FermQuad.kind, List.length_nil, List.length_cons]

theorem retainedSquare2_elab (a x d2 x3 k : RnsVal) : ElabSpec (retainedSquare2 a x d2 x3 k) retainedSquare2Elab := by
  unfold retainedSquare2 retainedSquare2Elab
  refine ElabSpec.eq (ElabSpec.bind (retainedSquareLow2_elab a d2 x3 k) fun _ =>
    ElabSpec.bind (retainedSquarePair2_elab squarePrefix_pos a.pairs d2.pairs x3.pairs k.pairs q _) fun _ =>
      assertFermVecQuadLinZero_elab fermWs_pos _ _ _ _ q _) ?_
  simp only [Nat.add_assoc, FermQuad.kind, List.length_nil, List.length_cons]

theorem retainedSquare2_checked {aff : Prop} (a x d2 x3 k : RnsVal)
    (ha : aff → RnsAffine a) (hx : aff → RnsAffine x) (hd2 : aff → RnsAffine d2)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k) :
    Checked aff (retainedSquare2 a x d2 x3 k) (fun _ => True) := by
  unfold retainedSquare2
  refine Checked.bind (retainedSquareLow2_checked a d2 x3 k ha hd2 hx3 hk) fun _ _ => ?_
  refine Checked.bind (retainedSquarePair2_checked squarePrefix_pos a.pairs d2.pairs x3.pairs k.pairs q _
    (fun h => (ha h).2.1) (fun h => (hd2 h).2.1) (fun h => (hx3 h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
  exact assertFermVecQuadLinZero_checked fermWs_pos _ _ _ _ q _
    (fun h => (ha h).2.2) (fun _ _ hx' => by simp at hx')
    (fun h x' hx' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact (hd2 h).2.2
      · exact (hx3 h).2.2)
    (fun h => (hk h).2.2)

theorem retainedSquare2_safe {n : ℕ} (a x d2 x3 k : RnsVal)
    (ha : RnsReads n a) (hx : RnsReads n x) (hd2 : RnsReads n d2) (hx3 : RnsReads n x3) (hk : RnsReads n k) :
    Safe n (retainedSquare2 a x d2 x3 k) (fun _ _ => True) := by
  unfold retainedSquare2
  refine Safe.bind (retainedSquareLow2_safe a d2 x3 k ha hd2 hx3 hk) fun m hm _ _ => ?_
  refine Safe.bind (retainedSquarePair2_safe squarePrefix_pos a.pairs d2.pairs x3.pairs k.pairs q _
    (pairReads_mono hm ha.2.1) (pairReads_mono hm hd2.2.1) (pairReads_mono hm hx3.2.1) (pairReads_mono hm hk.2.1)) fun m' hm' _ _ => ?_
  have hm2 : n ≤ m' := le_trans hm hm'
  exact assertFermVecQuadLinZero_safe fermWs_pos _ _ _ _ q _
    (fermReads_mono hm2 ha.2.2) (fun _ hx' => by simp at hx')
    (fun x' hx' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact fermReads_mono hm2 hd2.2.2
      · exact fermReads_mono hm2 hx3.2.2)
    (fermReads_mono hm2 hk.2.2)

theorem retainedSquare2_sound_skip (env : Environment K) (a x d2 x3 k : RnsVal) (va vx vd2 vx3 vk : ℤ)
    (hd2v : vd2 = 2 * vx)
    (ha : RnsRepresentsSkip 31 env a va)
    (hx : RnsRepresentsSkip 31 env x vx) (hd2 : RnsRepresentsSkip 31 env d2 vd2)
    (hx3 : RnsRepresentsSkip 31 env x3 vx3) (hk : RnsRepresentsSkip 31 env k vk) :
    soundJudge env (retainedSquare2 a x d2 x3 k)
      (fun _ => squareRetainedModulus ∣ va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ))) := by
  unfold retainedSquare2
  have hlow := retainedSquareLow2_sound_skip env a d2 x3 k va vd2 vx3 vk ha hd2 hx3 hk
  refine soundJudge.bind hlow fun _ hp => ?_
  refine soundJudge.bind (retainedSquarePair2_sound_skip env squarePrefix_pos squarePrefix_no31_2
    a.pairs d2.pairs x3.pairs k.pairs q _ va vd2 vx3 vk ha.2.1 hd2.2.1 hx3.2.1 hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr a.ferms) [] [d2.ferms, x3.ferms] k.ferms q _
    (va*va) vk [] [vd2, vx3]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hd2.2.2 (List.Forall₂.cons hx3.2.2 List.Forall₂.nil)) hk.2.2) fun _ hferm => ?_
  apply square_retained_modulus_dvd _ hp
  · intro m hm; convert hpair.1 m hm using 1 <;> ring
  · convert hpair.2 using 1 <;> ring
  · intro m hm; simpa [add_assoc] using hferm m hm

theorem retainedSquare2_complete_skip (env : ProverEnvironment K) (a x d2 x3 k : RnsVal) (va vx vd2 vx3 vk : ℤ)
    (hd2v : vd2 = 2 * vx)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va)
    (hx : RnsRepresentsSkip 31 env.toEnvironment x vx)
    (hd2 : RnsRepresentsSkip 31 env.toEnvironment d2 vd2)
    (hx3 : RnsRepresentsSkip 31 env.toEnvironment x3 vx3)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hz : va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0) :
    completeJudge env (retainedSquare2 a x d2 x3 k) (fun _ => True) := by
  unfold retainedSquare2
  refine completeJudge.bind (retainedSquareLow2_complete_skip env a d2 x3 k va vd2 vx3 vk ha hd2 hx3 hk hz) fun _ _ => ?_
  have hz2 : va * va - vd2 - vx3 - (q : ℤ) * vk + (4 * (q : ℤ)) = 0 := by linarith
  refine completeJudge.bind (retainedSquarePair2_complete_skip env squarePrefix_pos squarePrefix_no31_2
    a.pairs d2.pairs x3.pairs k.pairs q _ va vd2 vx3 vk ha.2.1 hd2.2.1 hx3.2.1 hk.2.1 hz2) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr a.ferms) [] [d2.ferms, x3.ferms] k.ferms q _
    (va*va) vk [] [vd2, vx3]
    ⟨va, ha.2.2, rfl⟩ List.Forall₂.nil
    (List.Forall₂.cons hd2.2.2 (List.Forall₂.cons hx3.2.2 List.Forall₂.nil)) hk.2.2
    (by simpa [add_assoc] using hz)


end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

attribute [local irreducible] highValue triangleBuckets quotientBuckets bucketValue wordVal retainedSquare2 retainedSquareLow retainedSquarePair2 squareWindowNZ1 squareWindow squarePublicBias

def squareResidual2 (env : Environment K) (x : Word 254) (k : Word 256) (d f : ℤ) : ℤ :=
  (wordVal env x : ℤ)*(wordVal env x : ℤ) - d - f - certQ*wordVal env k + 4*certQ

def integratedSquare2 (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 35) : Circuit K Unit := do
  retainedSquare2 a x d2 x3 k
  let _ ← squareWindowNZ1 xhi.toList khi.toList 33
  pure ()

private theorem seqCost2 {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : Count)
    (hc : CostIs c cc) (hd : CostIs d cd) :
    CostIs (do c; let _ ← d; pure ()) (cc + cd) := by
  refine costIs_eq (CostIs.bind hc fun _ => CostIs.bind hd fun _ => CostIs.pure ()) ?_
  cases cc; cases cd; rfl

private theorem seqElab2 {α : Type} (c : Circuit K Unit) (d : Circuit K α) (cc cd : ℕ)
    (hc : ElabSpec c cc) (hd : ElabSpec d cd) :
    ElabSpec (do c; let _ ← d; pure ()) (cc + cd) := by
  exact ElabSpec.eq (ElabSpec.bind hc fun _ => ElabSpec.bind hd fun _ => ElabSpec.pure ()) (by omega)

private theorem seqChecked2 {α : Type} {aff : Prop} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Checked aff c (fun _ => True)) (hd : Checked aff d (fun _ => True)) :
    Checked aff (do c; let _ ← d; pure ()) (fun _ => True) := by
  exact Checked.bind hc fun _ _ => Checked.bind hd fun _ _ => Checked.pure () (fun _ => trivial)

private theorem seqSafe2 {α : Type} {n : ℕ} (c : Circuit K Unit) (d : Circuit K α)
    (hc : Safe n c (fun _ _ => True)) (hd : ∀ m, n ≤ m → Safe m d (fun _ _ => True)) :
    Safe n (do c; let _ ← d; pure ()) (fun _ _ => True) := by
  exact Safe.bind hc fun m hm _ _ => Safe.bind (hd m hm) fun _ _ _ _ => Safe.pure () (fun _ _ => trivial)

private theorem list_of_word2 {n : ℕ} (P : Wire → Prop) (v : Word n) (hv : ∀ i : Fin n, P v[i]) : ∀ x ∈ v.toList, P x := by
  intro x hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  have hin : i < n := by simpa using hi
  rw [← he, Vector.getElem_toList]
  exact hv ⟨i, hin⟩

private theorem affine_list2 {n : ℕ} (v : Word n) (hv : Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW v) : AffineList v.toList := by
  apply list_of_word2
  intro i
  exact hv i.val i.isLt

private theorem reads_list2 {m n : ℕ} (v : Word n) (hv : ReadsW m v) : ReadsList m v.toList := by
  apply list_of_word2
  intro i
  exact hv i.val i.isLt

theorem integratedSquare2_cost (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 35) :
    CostIs (integratedSquare2 a x d2 x3 k xhi khi) (retainedSquare2Cost + squareWindowNZ1CostConst) := by
  unfold integratedSquare2
  exact seqCost2 _ _ _ _ (retainedSquare2_cost a x d2 x3 k) (squareWindowNZ1_cost_const xhi khi)

theorem integratedSquare2_elab (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 35) :
    ElabSpec (integratedSquare2 a x d2 x3 k xhi khi) (retainedSquare2Elab + squareWindowNZ1ElabConst) := by
  unfold integratedSquare2
  exact seqElab2 _ _ _ _ (retainedSquare2_elab a x d2 x3 k) (squareWindowNZ1_elab_eq xhi khi)

theorem integratedSquare2_checked {aff : Prop} (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 35)
    (ha : aff → RnsAffine a) (hx : aff → RnsAffine x) (hd2 : aff → RnsAffine d2)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k)
    (hxi : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW xhi)
    (hki : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW khi) :
    Checked aff (integratedSquare2 a x d2 x3 k xhi khi) (fun _ => True) := by
  unfold integratedSquare2
  apply seqChecked2 _ _ (retainedSquare2_checked a x d2 x3 k ha hx hd2 hx3 hk)
  exact Checked.weaken (squareWindowNZ1_checked xhi.toList khi.toList 33
    (fun h => affine_list2 xhi (hxi h)) (fun h => affine_list2 khi (hki h))) (fun _ _ => trivial)

theorem integratedSquare2_safe {n : ℕ} (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 35)
    (ha : RnsReads n a) (hx : RnsReads n x) (hd2 : RnsReads n d2)
    (hx3 : RnsReads n x3) (hk : RnsReads n k)
    (hxi : ReadsW n xhi) (hki : ReadsW n khi) :
    Safe n (integratedSquare2 a x d2 x3 k xhi khi) (fun _ _ => True) := by
  unfold integratedSquare2
  apply seqSafe2 _ _ (retainedSquare2_safe a x d2 x3 k ha hx hd2 hx3 hk)
  intro m hm
  exact Safe.weaken (squareWindowNZ1_safe xhi.toList khi.toList 33
    (reads_list2 xhi (fun i hi => (hxi i hi).mono hm))
    (reads_list2 khi (fun i hi => (hki i hi).mono hm))) (fun _ _ _ => trivial)

theorem integratedSquare2_sound_skip (env : Environment K)
    (a x d2 x3 k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (x1 x3w : Word 254) (va vx vd2 vx3 vk : ℤ)
    (hd2v : vd2 = 2 * vx)
    (hx1v : vx = wordVal env x1) (hx3v : vx3 = wordVal env x3w)
    (hx1bound : wordVal env x1 < certT)
    (ha : RnsRepresentsSkip 31 env a va)
    (hx : RnsRepresentsSkip 31 env x vx)
    (hd2 : RnsRepresentsSkip 31 env d2 vd2)
    (hx3 : RnsRepresentsSkip 31 env x3 vx3)
    (hk : RnsRepresentsSkip 31 env k vk)
    (hax : va = wordVal env (xlo ++ xhi))
    (hkx : vk = wordVal env (klo ++ khi)) :
    soundJudge env (integratedSquare2 a x d2 x3 k xhi khi)
      (fun _ => squareResidual2 env (xlo ++ xhi) (klo ++ khi) vd2 vx3 = 0) := by
  unfold integratedSquare2
  refine soundJudge.bind (retainedSquare2_sound_skip env a x d2 x3 k va vx vd2 vx3 vk hd2v ha hx hd2 hx3 hk) fun _ hdv => ?_
  have hq : (q : ℤ) = certQ := by rfl
  have hEq : squareResidual2 env (xlo ++ xhi) (klo ++ khi) vd2 vx3 =
      va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) := by
    dsimp only [squareResidual2]
    rw [← hax, ← hkx, ← hq]; ring
  have hdv' : squareRetainedModulus ∣ squareResidual2 env (xlo ++ xhi) (klo ++ khi) vd2 vx3 := by
    rw [hEq]; exact hdv
  have hres_eq : squareResidual2 env (xlo ++ xhi) (klo ++ khi) vd2 vx3 =
      squareResidual env (xlo ++ xhi) (klo ++ khi) (wordVal env x1) (wordVal env x1) (wordVal env x3w) := by
    dsimp only [squareResidual2, squareResidual]
    rw [hd2v, hx1v, hx3v]; ring
  rw [hres_eq] at hdv'
  have hx1z : 0 ≤ (wordVal env x1 : ℤ) ∧ (wordVal env x1 : ℤ) < certT :=
    ⟨by positivity, hx1bound⟩
  have hx3z : 0 ≤ (wordVal env x3w : ℤ) ∧ (wordVal env x3w : ℤ) < certT := by
    constructor
    · positivity
    · have h := wordVal_lt env x3w
      change (wordVal env x3w : ℤ) < (2:ℤ)^254
      exact_mod_cast h
  refine soundJudge.bind (squareWindowNZ1_sound_concrete env xlo xhi klo khi
    (wordVal env x1) (wordVal env x1) (wordVal env x3w) hx1z hx1z hx3z hdv') fun _ hz => ?_
  exact soundJudge.pure () (by rw [hres_eq]; exact hz)

theorem integratedSquare2_complete_skip (env : ProverEnvironment K)
    (a x d2 x3 k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 35)
    (x1 x3w : Word 254) (va vx vd2 vx3 vk : ℤ)
    (hd2v : vd2 = 2 * vx)
    (hx1v : vx = wordVal env.toEnvironment x1) (hx3v : vx3 = wordVal env.toEnvironment x3w)
    (hx1bound : wordVal env.toEnvironment x1 < certT)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va)
    (hx : RnsRepresentsSkip 31 env.toEnvironment x vx)
    (hd2 : RnsRepresentsSkip 31 env.toEnvironment d2 vd2)
    (hx3 : RnsRepresentsSkip 31 env.toEnvironment x3 vx3)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hax : va = wordVal env.toEnvironment (xlo ++ xhi))
    (hkx : vk = wordVal env.toEnvironment (klo ++ khi))
    (hz : squareResidual2 env.toEnvironment (xlo ++ xhi) (klo ++ khi) vd2 vx3 = 0) :
    completeJudge env (integratedSquare2 a x d2 x3 k xhi khi) (fun _ => True) := by
  unfold integratedSquare2
  have hq : (q : ℤ) = certQ := by rfl
  have hz' : va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0 := by
    dsimp only [squareResidual2] at hz
    rw [← hax, ← hkx, ← hq] at hz
    linarith
  refine completeJudge.bind (retainedSquare2_complete_skip env a x d2 x3 k va vx vd2 vx3 vk hd2v ha hx hd2 hx3 hk hz') fun _ _ => ?_
  have hres_eq : squareResidual2 env.toEnvironment (xlo ++ xhi) (klo ++ khi) vd2 vx3 =
      squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi)
        (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w) := by
    dsimp only [squareResidual2, squareResidual]
    rw [hd2v, hx1v, hx3v]; ring
  have hz0 : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ khi)
      (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w) = 0 := by
    rwa [← hres_eq]
  have hx1z : 0 ≤ (wordVal env.toEnvironment x1 : ℤ) ∧ (wordVal env.toEnvironment x1 : ℤ) < certT :=
    ⟨by positivity, hx1bound⟩
  have hx3z : 0 ≤ (wordVal env.toEnvironment x3w : ℤ) ∧ (wordVal env.toEnvironment x3w : ℤ) < certT := by
    constructor
    · positivity
    · have h := wordVal_lt env.toEnvironment x3w
      change (wordVal env.toEnvironment x3w : ℤ) < (2:ℤ)^254
      exact_mod_cast h
  exact completeJudge.bind (squareWindowNZ1_complete_concrete env xlo xhi klo khi
    (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w)
    hx1z hx1z hx3z hz0) fun _ _ => completeJudge.pure () trivial

end GF2BatchTileTree.HighWindow

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
open Solution.BabyJubJubScalarMulGF2.GF2MontHelpersRns
open Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
open Solution.BabyJubJubScalarMulGF2.WeierWitgen
open Solution.BabyJubJubScalarMulGF2.HighWindowLowWordThree
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

attribute [local irreducible] highValue triangleBuckets quotientBuckets bucketValue wordVal retainedSquare2 retainedSquareLow retainedSquarePair2 squareWindowNZ1 squareWindow squarePublicBias

def wordSquare2 (a x d2 x3 k : RnsVal) (lam : Word 254) (kw : Word 255) : Circuit K Unit :=
  integratedSquare2 a x d2 x3 k (squareXHigh lam) (squareKHigh kw)

theorem wordSquare2_cost (a x d2 x3 k : RnsVal) (lam : Word 254) (kw : Word 255) :
    CostIs (wordSquare2 a x d2 x3 k lam kw) (retainedSquare2Cost + squareWindowNZ1CostConst) := by
  exact integratedSquare2_cost a x d2 x3 k (squareXHigh lam) (squareKHigh kw)

theorem wordSquare2_elab (a x d2 x3 k : RnsVal) (lam : Word 254) (kw : Word 255) :
    ElabSpec (wordSquare2 a x d2 x3 k lam kw) (retainedSquare2Elab + squareWindowNZ1ElabConst) := by
  exact integratedSquare2_elab a x d2 x3 k (squareXHigh lam) (squareKHigh kw)

theorem wordSquare2_checked {aff : Prop} (a x d2 x3 k : RnsVal) (lam : Word 254) (kw : Word 255)
    (ha : aff → RnsAffine a) (hx : aff → RnsAffine x) (hd2 : aff → RnsAffine d2)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (wordSquare2 a x d2 x3 k lam kw) (fun _ => True) := by
  apply integratedSquare2_checked a x d2 x3 k (squareXHigh lam) (squareKHigh kw) ha hx hd2 hx3 hk
  · intro h; exact affine_sliceWord 221 33 (hlam h)
  · intro h; exact affine_sliceWord 221 35 (hkw h)

theorem wordSquare2_safe {n : ℕ} (a x d2 x3 k : RnsVal) (lam : Word 254) (kw : Word 255)
    (ha : RnsReads n a) (hx : RnsReads n x) (hd2 : RnsReads n d2)
    (hx3 : RnsReads n x3) (hk : RnsReads n k)
    (hlam : ReadsW n lam) (hkw : ReadsW n kw) :
    Safe n (wordSquare2 a x d2 x3 k lam kw) (fun _ _ => True) := by
  apply integratedSquare2_safe a x d2 x3 k (squareXHigh lam) (squareKHigh kw) ha hx hd2 hx3 hk
  · exact reads_sliceWord 221 33 hlam
  · exact reads_sliceWord 221 35 hkw

theorem wordSquare2_sound_skip (env : Environment K)
    (a x d2 x3 k : RnsVal) (lam x1 x3w : Word 254) (kw : Word 255)
    (ha : RnsRepresentsSkip 31 env a (wordVal env lam))
    (hx : RnsRepresentsSkip 31 env x (wordVal env x1))
    (hd2 : RnsRepresentsSkip 31 env d2 (2 * wordVal env x1))
    (hx3 : RnsRepresentsSkip 31 env x3 (wordVal env x3w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquare2 a x d2 x3 k lam kw)
      (fun _ => (wordVal env lam : ℤ) * wordVal env lam -
        (2 * wordVal env x1 + wordVal env x3w) -
        (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  have hs := integratedSquare2_sound_skip env a x d2 x3 k (squareXLow lam) (squareXHigh lam)
    (squareKLow kw) (squareKHigh kw) x1 x3w ((wordVal env lam : ℤ)) ((wordVal env x1 : ℤ))
    (2 * (wordVal env x1 : ℤ)) ((wordVal env x3w : ℤ)) ((wordVal env kw : ℤ))
    rfl rfl rfl (by
      have h := wordVal_lt env x1
      change (wordVal env x1 : ℤ) < (2:ℤ)^254
      exact_mod_cast h) ha hx hd2 hx3 hk
    (by rw [squareX_split]) (by rw [squareK_val])
  have hq : (q : ℤ) = certQ := by rfl
  unfold wordSquare2
  refine soundJudge.weaken hs fun _ h => ?_
  dsimp only [squareResidual2] at h
  rw [squareX_split, squareK_val, ← hq] at h
  linarith

theorem wordSquare2_complete_skip (env : ProverEnvironment K)
    (a x d2 x3 k : RnsVal) (lam x1 x3w : Word 254) (kw : Word 255)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment lam))
    (hx : RnsRepresentsSkip 31 env.toEnvironment x (wordVal env.toEnvironment x1))
    (hd2 : RnsRepresentsSkip 31 env.toEnvironment d2 (2 * wordVal env.toEnvironment x1))
    (hx3 : RnsRepresentsSkip 31 env.toEnvironment x3 (wordVal env.toEnvironment x3w))
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment kw))
    (hz : (wordVal env.toEnvironment lam : ℤ) * wordVal env.toEnvironment lam -
        (2 * wordVal env.toEnvironment x1 + wordVal env.toEnvironment x3w) -
        (q : ℤ) * wordVal env.toEnvironment kw + 4 * (q : ℤ) = 0) :
    completeJudge env (wordSquare2 a x d2 x3 k lam kw) (fun _ => True) := by
  have hq : (q : ℤ) = certQ := by rfl
  have hz' : squareResidual2 env.toEnvironment (squareXLow lam ++ squareXHigh lam) (squareKLow kw ++ squareKHigh kw)
      (2 * wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w) = 0 := by
    dsimp only [squareResidual2]
    rw [squareX_split, squareK_val, ← hq]
    linarith
  exact integratedSquare2_complete_skip env a x d2 x3 k (squareXLow lam) (squareXHigh lam)
    (squareKLow kw) (squareKHigh kw) x1 x3w ((wordVal env.toEnvironment lam : ℤ))
    ((wordVal env.toEnvironment x1 : ℤ)) (2 * (wordVal env.toEnvironment x1 : ℤ))
    ((wordVal env.toEnvironment x3w : ℤ)) ((wordVal env.toEnvironment kw : ℤ))
    rfl rfl rfl (by
      have h := wordVal_lt env.toEnvironment x1
      change (wordVal env.toEnvironment x1 : ℤ) < (2:ℤ)^254
      exact_mod_cast h) ha hx hd2 hx3 hk
    (by rw [squareX_split]) (by rw [squareK_val]) hz'


def integratedSquare2K33 (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 33) : Circuit K Unit := do
  retainedSquare2 a x d2 x3 k
  let _ ← squareWindowNZ1K33 xhi.toList khi.toList 33
  pure ()

theorem integratedSquare2K33_cost (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 33) :
    CostIs (integratedSquare2K33 a x d2 x3 k xhi khi) (retainedSquare2Cost + squareWindowNZ1K33CostConst) := by
  unfold integratedSquare2K33
  exact seqCost2 _ _ _ _ (retainedSquare2_cost a x d2 x3 k) (squareWindowNZ1K33_cost_const xhi khi)

theorem integratedSquare2K33_elab (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 33) :
    ElabSpec (integratedSquare2K33 a x d2 x3 k xhi khi) (retainedSquare2Elab + squareWindowNZ1K33ElabConst) := by
  unfold integratedSquare2K33
  exact seqElab2 _ _ _ _ (retainedSquare2_elab a x d2 x3 k) (squareWindowNZ1K33_elab_eq xhi khi)

theorem integratedSquare2K33_checked {aff : Prop} (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 33)
    (ha : aff → RnsAffine a) (hx : aff → RnsAffine x) (hd2 : aff → RnsAffine d2)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k)
    (hxi : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW xhi)
    (hki : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW khi) :
    Checked aff (integratedSquare2K33 a x d2 x3 k xhi khi) (fun _ => True) := by
  unfold integratedSquare2K33
  apply seqChecked2 _ _ (retainedSquare2_checked a x d2 x3 k ha hx hd2 hx3 hk)
  exact Checked.weaken (squareWindowNZ1K33_checked xhi.toList khi.toList 33
    (fun h => affine_list2 xhi (hxi h)) (fun h => affine_list2 khi (hki h))) (fun _ _ => trivial)

theorem integratedSquare2K33_safe {n : ℕ} (a x d2 x3 k : RnsVal) (xhi : Word 33) (khi : Word 33)
    (ha : RnsReads n a) (hx : RnsReads n x) (hd2 : RnsReads n d2)
    (hx3 : RnsReads n x3) (hk : RnsReads n k)
    (hxi : ReadsW n xhi) (hki : ReadsW n khi) :
    Safe n (integratedSquare2K33 a x d2 x3 k xhi khi) (fun _ _ => True) := by
  unfold integratedSquare2K33
  apply seqSafe2 _ _ (retainedSquare2_safe a x d2 x3 k ha hx hd2 hx3 hk)
  intro m hm
  exact Safe.weaken (squareWindowNZ1K33_safe xhi.toList khi.toList 33
    (reads_list2 xhi (fun i hi => (hxi i hi).mono hm))
    (reads_list2 khi (fun i hi => (hki i hi).mono hm))) (fun _ _ _ => trivial)

theorem integratedSquare2K33_sound_skip (env : Environment K)
    (a x d2 x3 k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 33)
    (x1 x3w : Word 254) (va vx vd2 vx3 vk : ℤ)
    (hd2v : vd2 = 2 * vx)
    (hx1v : vx = wordVal env x1) (hx3v : vx3 = wordVal env x3w)
    (hx1bound : wordVal env x1 < certT)
    (ha : RnsRepresentsSkip 31 env a va)
    (hx : RnsRepresentsSkip 31 env x vx)
    (hd2 : RnsRepresentsSkip 31 env d2 vd2)
    (hx3 : RnsRepresentsSkip 31 env x3 vx3)
    (hk : RnsRepresentsSkip 31 env k vk)
    (hax : va = wordVal env (xlo ++ xhi))
    (hkx : vk = wordVal env (klo ++ (khi ++ zeroWord 2))) :
    soundJudge env (integratedSquare2K33 a x d2 x3 k xhi khi)
      (fun _ => squareResidual2 env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) vd2 vx3 = 0) := by
  unfold integratedSquare2K33
  refine soundJudge.bind (retainedSquare2_sound_skip env a x d2 x3 k va vx vd2 vx3 vk hd2v ha hx hd2 hx3 hk) fun _ hdv => ?_
  have hq : (q : ℤ) = certQ := by rfl
  have hEq : squareResidual2 env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) vd2 vx3 =
      va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) := by
    dsimp only [squareResidual2]
    rw [← hax, ← hkx, ← hq]; ring
  have hdv' : squareRetainedModulus ∣ squareResidual2 env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) vd2 vx3 := by
    rw [hEq]; exact hdv
  have hres_eq : squareResidual2 env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) vd2 vx3 =
      squareResidual env (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) (wordVal env x1) (wordVal env x1) (wordVal env x3w) := by
    dsimp only [squareResidual2, squareResidual]
    rw [hd2v, hx1v, hx3v]; ring
  rw [hres_eq] at hdv'
  have hx1z : 0 ≤ (wordVal env x1 : ℤ) ∧ (wordVal env x1 : ℤ) < certT :=
    ⟨by positivity, hx1bound⟩
  have hx3z : 0 ≤ (wordVal env x3w : ℤ) ∧ (wordVal env x3w : ℤ) < certT := by
    constructor
    · positivity
    · have h := wordVal_lt env x3w
      change (wordVal env x3w : ℤ) < (2:ℤ)^254
      exact_mod_cast h
  refine soundJudge.bind (squareWindowNZ1K33_sound_concrete env xlo xhi klo khi
    (wordVal env x1) (wordVal env x1) (wordVal env x3w) hx1z hx1z hx3z hdv') fun _ hz => ?_
  exact soundJudge.pure () (by rw [hres_eq]; exact hz)

theorem integratedSquare2K33_complete_skip (env : ProverEnvironment K)
    (a x d2 x3 k : RnsVal) (xlo : Word 221) (xhi : Word 33) (klo : Word 221) (khi : Word 33)
    (x1 x3w : Word 254) (va vx vd2 vx3 vk : ℤ)
    (hd2v : vd2 = 2 * vx)
    (hx1v : vx = wordVal env.toEnvironment x1) (hx3v : vx3 = wordVal env.toEnvironment x3w)
    (hx1bound : wordVal env.toEnvironment x1 < certT)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a va)
    (hx : RnsRepresentsSkip 31 env.toEnvironment x vx)
    (hd2 : RnsRepresentsSkip 31 env.toEnvironment d2 vd2)
    (hx3 : RnsRepresentsSkip 31 env.toEnvironment x3 vx3)
    (hk : RnsRepresentsSkip 31 env.toEnvironment k vk)
    (hax : va = wordVal env.toEnvironment (xlo ++ xhi))
    (hkx : vk = wordVal env.toEnvironment (klo ++ (khi ++ zeroWord 2)))
    (hz : squareResidual2 env.toEnvironment (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) vd2 vx3 = 0) :
    completeJudge env (integratedSquare2K33 a x d2 x3 k xhi khi) (fun _ => True) := by
  unfold integratedSquare2K33
  have hq : (q : ℤ) = certQ := by rfl
  have hz' : va * va - (vd2 + vx3) - (q : ℤ) * vk + (4 * (q : ℤ)) = 0 := by
    dsimp only [squareResidual2] at hz
    rw [← hax, ← hkx, ← hq] at hz
    linarith
  refine completeJudge.bind (retainedSquare2_complete_skip env a x d2 x3 k va vx vd2 vx3 vk hd2v ha hx hd2 hx3 hk hz') fun _ _ => ?_
  have hres_eq : squareResidual2 env.toEnvironment (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2)) vd2 vx3 =
      squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2))
        (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w) := by
    dsimp only [squareResidual2, squareResidual]
    rw [hd2v, hx1v, hx3v]; ring
  have hz0 : squareResidual env.toEnvironment (xlo ++ xhi) (klo ++ (khi ++ zeroWord 2))
      (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w) = 0 := by
    rwa [← hres_eq]
  have hx1z : 0 ≤ (wordVal env.toEnvironment x1 : ℤ) ∧ (wordVal env.toEnvironment x1 : ℤ) < certT :=
    ⟨by positivity, hx1bound⟩
  have hx3z : 0 ≤ (wordVal env.toEnvironment x3w : ℤ) ∧ (wordVal env.toEnvironment x3w : ℤ) < certT := by
    constructor
    · positivity
    · have h := wordVal_lt env.toEnvironment x3w
      change (wordVal env.toEnvironment x3w : ℤ) < (2:ℤ)^254
      exact_mod_cast h
  exact completeJudge.bind (squareWindowNZ1K33_complete_concrete_true env xlo xhi klo khi
    (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w)
    hx1z hx1z hx3z hz0) fun _ _ => completeJudge.pure () trivial

def wordSquare2K2 (a x d2 x3 k : RnsVal) (lam : Word 254) (kw : Word 254) : Circuit K Unit :=
  integratedSquare2K33 a x d2 x3 k (squareXHigh lam) (squareKHigh33 kw)

theorem wordSquare2K2_cost (a x d2 x3 k : RnsVal) (lam kw : Word 254) :
    CostIs (wordSquare2K2 a x d2 x3 k lam kw) (retainedSquare2Cost + squareWindowNZ1K33CostConst) :=
  integratedSquare2K33_cost a x d2 x3 k (squareXHigh lam) (squareKHigh33 kw)

theorem wordSquare2K2_elab (a x d2 x3 k : RnsVal) (lam kw : Word 254) :
    ElabSpec (wordSquare2K2 a x d2 x3 k lam kw) (retainedSquare2Elab + squareWindowNZ1K33ElabConst) :=
  integratedSquare2K33_elab a x d2 x3 k (squareXHigh lam) (squareKHigh33 kw)

theorem wordSquare2K2_checked {aff : Prop} (a x d2 x3 k : RnsVal) (lam kw : Word 254)
    (ha : aff → RnsAffine a) (hx : aff → RnsAffine x) (hd2 : aff → RnsAffine d2)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hkw : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW kw) :
    Checked aff (wordSquare2K2 a x d2 x3 k lam kw) (fun _ => True) := by
  apply integratedSquare2K33_checked a x d2 x3 k (squareXHigh lam) (squareKHigh33 kw) ha hx hd2 hx3 hk
  · intro h; exact affine_sliceWord 221 33 (hlam h)
  · intro h; exact Solution.BabyJubJubScalarMulGF2.GF2RnsOps.affine_sliceWord 221 33 (hkw h)

theorem wordSquare2K2_safe {n : ℕ} (a x d2 x3 k : RnsVal) (lam kw : Word 254)
    (ha : RnsReads n a) (hx : RnsReads n x) (hd2 : RnsReads n d2)
    (hx3 : RnsReads n x3) (hk : RnsReads n k)
    (hlam : ReadsW n lam) (hkw : ReadsW n kw) :
    Safe n (wordSquare2K2 a x d2 x3 k lam kw) (fun _ _ => True) := by
  apply integratedSquare2K33_safe a x d2 x3 k (squareXHigh lam) (squareKHigh33 kw) ha hx hd2 hx3 hk
  · exact reads_sliceWord 221 33 hlam
  · exact Solution.BabyJubJubScalarMulGF2.GF2RnsOps.reads_sliceWord 221 33 hkw

theorem wordSquare2K2_sound_skip (env : Environment K)
    (a x d2 x3 k : RnsVal) (lam x1 x3w : Word 254) (kw : Word 254)
    (ha : RnsRepresentsSkip 31 env a (wordVal env lam))
    (hx : RnsRepresentsSkip 31 env x (wordVal env x1))
    (hd2 : RnsRepresentsSkip 31 env d2 (2 * wordVal env x1))
    (hx3 : RnsRepresentsSkip 31 env x3 (wordVal env x3w))
    (hk : RnsRepresentsSkip 31 env k (wordVal env kw)) :
    soundJudge env (wordSquare2K2 a x d2 x3 k lam kw)
      (fun _ => (wordVal env lam : ℤ) * wordVal env lam -
        (2 * wordVal env x1 + wordVal env x3w) -
        (q : ℤ) * wordVal env kw + 4 * (q : ℤ) = 0) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) = wordVal env kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have hs := integratedSquare2K33_sound_skip env a x d2 x3 k (squareXLow lam) (squareXHigh lam)
    (squareKLow kw255) (squareKHigh33 kw) x1 x3w ((wordVal env lam : ℤ)) ((wordVal env x1 : ℤ))
    (2 * (wordVal env x1 : ℤ)) ((wordVal env x3w : ℤ)) ((wordVal env kw : ℤ))
    rfl rfl rfl (by
      have h := wordVal_lt env x1
      change (wordVal env x1 : ℤ) < (2:ℤ)^254
      exact_mod_cast h) ha hx hd2 hx3 hk
    (by rw [squareX_split]) (by rw [hkval])
  have hq : (q : ℤ) = certQ := by rfl
  unfold wordSquare2K2
  refine soundJudge.weaken hs fun _ h => ?_
  dsimp only [squareResidual2] at h
  rw [squareX_split, hkval, ← hq] at h
  linarith

theorem wordSquare2K2_complete_skip (env : ProverEnvironment K)
    (a x d2 x3 k : RnsVal) (lam x1 x3w : Word 254) (kw : Word 254)
    (ha : RnsRepresentsSkip 31 env.toEnvironment a (wordVal env.toEnvironment lam))
    (hx : RnsRepresentsSkip 31 env.toEnvironment x (wordVal env.toEnvironment x1))
    (hd2 : RnsRepresentsSkip 31 env.toEnvironment d2 (2 * wordVal env.toEnvironment x1))
    (hx3 : RnsRepresentsSkip 31 env.toEnvironment x3 (wordVal env.toEnvironment x3w))
    (hk : RnsRepresentsSkip 31 env.toEnvironment k (wordVal env.toEnvironment kw))
    (hz : (wordVal env.toEnvironment lam : ℤ) * wordVal env.toEnvironment lam -
        (2 * wordVal env.toEnvironment x1 + wordVal env.toEnvironment x3w) -
        (q : ℤ) * wordVal env.toEnvironment kw + 4 * (q : ℤ) = 0) :
    completeJudge env (wordSquare2K2 a x d2 x3 k lam kw) (fun _ => True) := by
  let kw255 : Word 255 := zextWord kw 1
  have hkhi : squareKHigh kw255 = squareKHigh33 kw ++ zeroWord 2 := squareKHigh_zext kw
  have hkval : wordVal env.toEnvironment (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2)) =
      wordVal env.toEnvironment kw := by
    rw [← hkhi, squareK_val, wordVal_zextWord]
  have hq : (q : ℤ) = certQ := by rfl
  have hz' : squareResidual2 env.toEnvironment (squareXLow lam ++ squareXHigh lam)
      (squareKLow kw255 ++ (squareKHigh33 kw ++ zeroWord 2))
      (2 * wordVal env.toEnvironment x1) (wordVal env.toEnvironment x3w) = 0 := by
    dsimp only [squareResidual2]
    rw [squareX_split, hkval, ← hq]
    linarith
  exact integratedSquare2K33_complete_skip env a x d2 x3 k (squareXLow lam) (squareXHigh lam)
    (squareKLow kw255) (squareKHigh33 kw) x1 x3w ((wordVal env.toEnvironment lam : ℤ))
    ((wordVal env.toEnvironment x1 : ℤ)) (2 * (wordVal env.toEnvironment x1 : ℤ))
    ((wordVal env.toEnvironment x3w : ℤ)) ((wordVal env.toEnvironment kw : ℤ))
    rfl rfl rfl (by
      have h := wordVal_lt env.toEnvironment x1
      change (wordVal env.toEnvironment x1 : ℤ) < (2:ℤ)^254
      exact_mod_cast h) ha hx hd2 hx3 hk
    (by rw [squareX_split]) (by rw [hkval]) hz'

def highX3Same (lam x : Word 254) (lamR xR : RnsVal) : Circuit K (Word 254 × RnsVal) := do
  let (x3,k2) ← witnessPair508 (weierX3IR508 lam x x)
  let x3R ← toRns x3
  let k2R ← fastToRnsSkip31 k2
  let x2R ← rnsMul2Skip31 xR
  wordSquare2K2 lamR xR x2R x3R k2R lam k2
  pure (x3,x3R)

def highX3SameCost : Count := ⟨508,0⟩ + toRnsCost 254 + fastToRnsSkip31Cost 254 + rnsMul2Skip31Cost + retainedSquare2Cost + squareWindowNZ1K33CostConst
def highX3SameElab : ℕ := 508 + toRnsElab 254 + fastToRnsSkip31Elab 254 + rnsMul2Skip31Elab + retainedSquare2Elab + squareWindowNZ1K33ElabConst

private theorem count_assoc_h3 (a b c : Count) : (a+b)+c = a+(b+c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem add_zero_h3 (a : Count) : a + Count.zero = a := by cases a; rfl

theorem highX3Same_cost (lam x : Word 254) (lamR xR : RnsVal) :
    CostIs (highX3Same lam x lamR xR) highX3SameCost := by
  unfold highX3Same
  refine costIs_eq (CostIs.bind (witnessPair508_cost _) fun p2 =>
    CostIs.bind (toRns_cost p2.1) fun x3R =>
    CostIs.bind (fastToRnsSkip31_cost p2.2) fun k2R =>
    CostIs.bind (rnsMul2Skip31_cost xR) fun x2R =>
    CostIs.bind (wordSquare2K2_cost lamR xR x2R x3R k2R lam p2.2) fun _ =>
    CostIs.pure _) ?_
  simp only [highX3SameCost, count_assoc_h3, add_zero_h3]

theorem highX3Same_elab (lam x : Word 254) (lamR xR : RnsVal) :
    ElabSpec (highX3Same lam x lamR xR) highX3SameElab := by
  unfold highX3Same
  refine ElabSpec.eq (ElabSpec.bind (witnessPair508_elab _) fun p2 =>
    ElabSpec.bind (toRns_elab p2.1) fun x3R =>
    ElabSpec.bind (fastToRnsSkip31_elab p2.2) fun k2R =>
    ElabSpec.bind (rnsMul2Skip31_elab xR) fun x2R =>
    ElabSpec.bind (wordSquare2K2_elab lamR xR x2R x3R k2R lam p2.2) fun _ =>
    ElabSpec.pure _) ?_
  simp only [highX3SameElab, Nat.add_assoc, Nat.add_zero]

theorem highX3Same_checked {aff : Prop} (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam) (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hlamR : aff → RnsAffine lamR) (hxR : aff → RnsAffine xR) :
    Checked aff (highX3Same lam x lamR xR) (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ RnsAffine r.2) := by
  unfold highX3Same
  refine Checked.bind (witnessPair508_checked _ (isIR_weierX3IR508 lam x x)) fun p2 hp2 => ?_
  refine Checked.bind (toRns_checked (fun h => (hp2 h).1)) fun x3R hx3R => ?_
  refine Checked.bind (fastToRnsSkip31_checked (fun h => (hp2 h).2)) fun k2R hk2R => ?_
  refine Checked.bind (rnsMul2Skip31_checked hxR) fun x2R hx2R => ?_
  refine Checked.bind (wordSquare2K2_checked lamR xR x2R x3R k2R lam p2.2 hlamR hxR hx2R hx3R hk2R hlam (fun h => (hp2 h).2)) fun _ _ => ?_
  exact Checked.pure (p2.1,x3R) (fun h => ⟨(hp2 h).1, hx3R h⟩)

theorem highX3Same_safe {n : ℕ} (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : ReadsW n lam) (hx : ReadsW n x) (hlamR : RnsReads n lamR) (hxR : RnsReads n xR) :
    Safe n (highX3Same lam x lamR xR) (fun m r => ReadsW m r.1 ∧ RnsReads m r.2) := by
  unfold highX3Same
  refine Safe.bind (witnessPair508_safe (weierX3IR508 lam x x) (fun k' hk _ _ hag =>
    eval_weierX3IR508_congr lam x x
      (fun i hi => (hlam i hi).mono hk _ _ hag)
      (fun i hi => (hx i hi).mono hk _ _ hag)
      (fun i hi => (hx i hi).mono hk _ _ hag))) fun k1 hk1 p2 hp2 => ?_
  refine Safe.bind (toRns_safe hp2.1) fun k2 hk2 x3R hx3R => ?_
  refine Safe.bind (fastToRnsSkip31_safe (readsW_mono hp2.2 hk2)) fun k3 hk3 k2R hk2R => ?_
  refine Safe.bind (rnsMul2Skip31_safe (rnsReads_mono (le_trans hk1 (le_trans hk2 hk3)) hxR)) fun k4 hk4 x2R hx2R => ?_
  refine Safe.bind (wordSquare2K2_safe lamR xR x2R x3R k2R lam p2.2
    (rnsReads_mono (le_trans hk1 (le_trans hk2 (le_trans hk3 hk4))) hlamR)
    (rnsReads_mono (le_trans hk1 (le_trans hk2 (le_trans hk3 hk4))) hxR)
    hx2R
    (rnsReads_mono (le_trans hk3 hk4) hx3R)
    (rnsReads_mono hk4 hk2R)
    (readsW_mono hlam (le_trans hk1 (le_trans hk2 (le_trans hk3 hk4))))
    (readsW_mono hp2.2 (le_trans hk2 (le_trans hk3 hk4)))) fun k5 hk5 _ _ => ?_
  exact Safe.pure (p2.1,x3R) fun k6 hk6 =>
    ⟨readsW_mono hp2.1 (le_trans hk2 (le_trans hk3 (le_trans hk4 (le_trans hk5 hk6)))),
     rnsReads_mono (le_trans hk3 (le_trans hk4 (le_trans hk5 hk6))) hx3R⟩

theorem highX3Same_sound (env : Environment K) (lam x : Word 254) (lamR xR : RnsVal)
    (hlamR : RnsRepresents env lamR (wordVal env lam))
    (hxR : RnsRepresents env xR (wordVal env x)) :
    soundJudge env (highX3Same lam x lamR xR) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - 2 * (wordVal env x : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  unfold highX3Same
  refine soundJudge.bind (witnessPair508_sound env _) fun p2 _ => ?_
  refine soundJudge.bind (toRns_sound env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine soundJudge.bind (fastToRnsSkip31_sound env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine soundJudge.bind (rnsMul2Skip31_sound env (rnsRepresents_skip 31 env hxR)) fun x2R hx2R => ?_
  refine soundJudge.bind (wordSquare2K2_sound_skip env lamR xR x2R x3R k2R lam x p2.1 p2.2
    (rnsRepresents_skip 31 env hlamR) (rnsRepresents_skip 31 env hxR)
    hx2R (rnsRepresents_skip 31 env hx3R) hk2R) fun _ heq => ?_
  refine soundJudge.pure (p2.1,x3R) ⟨?_, hx3R⟩
  have hc := congrArg (Int.cast : ℤ → Fq) heq
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc

theorem highX3Same_complete (env : ProverEnvironment K) (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q) (hx : wordVal env.toEnvironment x < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hxR : RnsRepresents env.toEnvironment xR (wordVal env.toEnvironment x)) :
    completeJudge env (highX3Same lam x lamR xR) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) =
        (wordVal env.toEnvironment lam : Fq) ^ 2 - 2 * (wordVal env.toEnvironment x : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  unfold highX3Same
  have hspec := weierX3Raw_spec hlam hx hx
  have hquot := weierX3Raw_quotient_lt254 hlam hx hx
  have heval := eval_weierX3IR508 lam x x env
  rcases hraw : weierX3Raw (wordVal env.toEnvironment lam) (wordVal env.toEnvironment x) (wordVal env.toEnvironment x) with ⟨vx3, vk2⟩
  rw [hraw] at hspec hquot
  dsimp only at hspec hquot
  have heval' : (weierX3IR508 lam x x).eval env = pairBitsVec508 vx3 vk2 := by
    rw [heval]; unfold weierX3Value508; have hraw' := hraw; unfold weierX3Raw at hraw'; dsimp only at hraw'; rcases Prod.mk.inj hraw' with ⟨h1, h2⟩; rw [h1, h2]
  clear heval; rename' heval' => heval
  refine completeJudge.bind (witnessPair508_complete env _ (lt_trans hspec.1 q_lt_2_254) hquot heval) fun p2 hp2 => ?_
  have hx3lt : wordVal env.toEnvironment p2.1 < q := by rw [hp2.1]; exact hspec.1
  have hnat : wordVal env.toEnvironment lam * wordVal env.toEnvironment lam + 4 * q =
      wordVal env.toEnvironment p2.2 * q + wordVal env.toEnvironment p2.1 +
      wordVal env.toEnvironment x + wordVal env.toEnvironment x := by
    rw [hp2.1, hp2.2]; exact hspec.2.2
  have heqZ : (wordVal env.toEnvironment lam : ℤ) * (wordVal env.toEnvironment lam : ℤ) -
      ((wordVal env.toEnvironment x : ℤ) + ((wordVal env.toEnvironment x : ℤ) + (wordVal env.toEnvironment p2.1 : ℤ))) -
      (q : ℤ) * (wordVal env.toEnvironment p2.2 : ℤ) + 4 * (q : ℤ) = 0 := by
    have hgen : ∀ a b c d e f : ℕ, a * a + 4 * f = e * f + d + b + c →
        (a : ℤ) * a - (b + (c + d)) - f * e + 4 * f = 0 := by
      intro a b c d e f h; zify at h; linarith only [h]
    exact hgen _ _ _ _ _ _ hnat
  refine completeJudge.bind (toRns_complete env (by simp [pow2W]) p2.1) fun x3R hx3R => ?_
  refine completeJudge.bind (fastToRnsSkip31_complete env (by simp [pow2W]) p2.2) fun k2R hk2R => ?_
  refine completeJudge.bind (rnsMul2Skip31_complete env (rnsRepresents_skip 31 env.toEnvironment hxR)) fun x2R hx2R => ?_
  have hz : (wordVal env.toEnvironment lam : ℤ) * wordVal env.toEnvironment lam -
      (2 * wordVal env.toEnvironment x + wordVal env.toEnvironment p2.1) -
      (q : ℤ) * wordVal env.toEnvironment p2.2 + 4 * (q : ℤ) = 0 := by
    linarith only [heqZ]
  refine completeJudge.bind (wordSquare2K2_complete_skip env lamR xR x2R x3R k2R lam x p2.1 p2.2
    (rnsRepresents_skip 31 env.toEnvironment hlamR)
    (rnsRepresents_skip 31 env.toEnvironment hxR)
    hx2R
    (rnsRepresents_skip 31 env.toEnvironment hx3R)
    hk2R hz) fun _ _ => ?_
  refine completeJudge.pure (p2.1,x3R) ⟨hx3lt, ?_, hx3R⟩
  have hc := congrArg (Int.cast : ℤ → Fq) heqZ
  simp only [Int.cast_zero, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat] at hc
  have hq0 : (q : Fq) = 0 := ZMod.natCast_self q
  rw [hq0, zero_mul, sub_zero, mul_zero, add_zero] at hc
  linear_combination -hc




end GF2BatchTileTree.HighWindow

namespace OptTangent
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (q Fq)
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.WeierRnsStep
open GF2BatchTileTree.HighWindow

abbrev doubleX3Same (lam x : Word 254) (lamR xR : RnsVal) := highX3Same lam x lamR xR

theorem doubleX3Same_cost (lam x : Word 254) (lamR xR : RnsVal) :
    CostIs (doubleX3Same lam x lamR xR) highX3SameCost := highX3Same_cost lam x lamR xR

theorem doubleX3Same_elab (lam x : Word 254) (lamR xR : RnsVal) :
    ElabSpec (doubleX3Same lam x lamR xR) highX3SameElab := highX3Same_elab lam x lamR xR

theorem doubleX3Same_checked {aff : Prop} (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW lam)
    (hx : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW x)
    (hlamR : aff → RnsAffine lamR) (hxR : aff → RnsAffine xR) :
    Checked aff (doubleX3Same lam x lamR xR) (fun r => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW r.1 ∧ RnsAffine r.2) :=
  highX3Same_checked lam x lamR xR hlam hx hlamR hxR

theorem doubleX3Same_safe {n : ℕ} (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : ReadsW n lam) (hx : ReadsW n x) (hlamR : RnsReads n lamR) (hxR : RnsReads n xR) :
    Safe n (doubleX3Same lam x lamR xR) (fun m r => ReadsW m r.1 ∧ RnsReads m r.2) :=
  highX3Same_safe lam x lamR xR hlam hx hlamR hxR

theorem doubleX3Same_sound (env : Environment K) (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : RnsRepresents env lamR (wordVal env lam))
    (hx : RnsRepresents env xR (wordVal env x)) :
    soundJudge env (doubleX3Same lam x lamR xR) (fun r =>
      (wordVal env r.1 : Fq) = (wordVal env lam : Fq) ^ 2 - (wordVal env x : Fq) - (wordVal env x : Fq) ∧
      RnsRepresents env r.2 (wordVal env r.1)) := by
  have h := highX3Same_sound env lam x lamR xR hlam hx
  unfold doubleX3Same
  refine soundJudge.weaken h fun r hr => ?_
  refine ⟨?_, hr.2⟩
  rw [hr.1]; ring

theorem doubleX3Same_complete (env : ProverEnvironment K) (lam x : Word 254) (lamR xR : RnsVal)
    (hlam : wordVal env.toEnvironment lam < q) (hx : wordVal env.toEnvironment x < q)
    (hlamR : RnsRepresents env.toEnvironment lamR (wordVal env.toEnvironment lam))
    (hxR : RnsRepresents env.toEnvironment xR (wordVal env.toEnvironment x)) :
    completeJudge env (doubleX3Same lam x lamR xR) (fun r =>
      wordVal env.toEnvironment r.1 < q ∧
      (wordVal env.toEnvironment r.1 : Fq) = (wordVal env lam : Fq) ^ 2 -
        (wordVal env x : Fq) - (wordVal env x : Fq) ∧
      RnsRepresents env.toEnvironment r.2 (wordVal env.toEnvironment r.1)) := by
  have h := highX3Same_complete env lam x lamR xR hlam hx hlamR hxR
  unfold doubleX3Same
  refine completeJudge.weaken h fun r hr => ?_
  refine ⟨hr.1, ?_, hr.2.2⟩
  rw [hr.2.1]; ring

end OptTangent
