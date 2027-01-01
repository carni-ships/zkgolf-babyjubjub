import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.RetainedPair
namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core Solution.BabyJubJubScalarMulGF2.GF2RnsVec
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def retainedSquarePairElab (ws : List ℕ) (q : ℕ) (bias : ℤ) : ℕ :=
  assertPairQuadLinZeroElab ws .sqr 0 3 q bias + assertMersQuadLinZeroElab 31 .sqr 0 3 q bias

theorem retainedSquarePair_elab {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ) :
    ElabSpec (retainedSquarePair hws a d e f k q bias) (retainedSquarePairElab ws q bias) := by
  unfold retainedSquarePair retainedSquarePairElab
  exact ElabSpec.bind (assertPairQuadLinZero_elab hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias) fun _ =>
    assertMersQuadLinZero_elab (by decide) (some (pairLastM ws a, none)) []
      [pairLastM ws d, pairLastM ws e, pairLastM ws f] (pairLastM ws k) q bias

theorem retainedSquarePair_checked {aff : Prop} {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ)
    (ha : aff → PairAffine a) (hd : aff → PairAffine d) (he : aff → PairAffine e)
    (hf : aff → PairAffine f) (hk : aff → PairAffine k) :
    Checked aff (retainedSquarePair hws a d e f k q bias) (fun _ => True) := by
  unfold retainedSquarePair
  refine Checked.bind (assertPairQuadLinZero_checked hws _ _ _ _ q bias
    (fun h => pairPrefix_affine ws a (ha h))
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact pairPrefix_affine ws d (hd h) | exact pairPrefix_affine ws e (he h) | exact pairPrefix_affine ws f (hf h))
    (fun h => pairPrefix_affine ws k (hk h))) fun _ _ => ?_
  exact assertMersQuadLinZero_checked (by decide) _ _ _ _ q bias
    (fun h => pairLastM_affine ws a (ha h))
    (fun _ _ hx => by simp at hx)
    (fun h x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact pairLastM_affine ws d (hd h) | exact pairLastM_affine ws e (he h) | exact pairLastM_affine ws f (hf h))
    (fun h => pairLastM_affine ws k (hk h))

theorem retainedSquarePair_safe {n : ℕ} {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ)
    (ha : PairReads n a) (hd : PairReads n d) (he : PairReads n e)
    (hf : PairReads n f) (hk : PairReads n k) :
    Safe n (retainedSquarePair hws a d e f k q bias) (fun _ _ => True) := by
  unfold retainedSquarePair
  refine Safe.bind (assertPairQuadLinZero_safe hws _ _ _ _ q bias
    (pairPrefix_reads n ws a ha)
    (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact pairPrefix_reads n ws d hd | exact pairPrefix_reads n ws e he | exact pairPrefix_reads n ws f hf)
    (pairPrefix_reads n ws k hk)) fun m hm _ _ => ?_
  exact assertMersQuadLinZero_safe (by decide) _ _ _ _ q bias
    (pairLastM_reads m ws a (pairReads_mono hm ha))
    (fun _ hx => by simp at hx)
    (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact pairLastM_reads m ws d (pairReads_mono hm hd) | exact pairLastM_reads m ws e (pairReads_mono hm he) | exact pairLastM_reads m ws f (pairReads_mono hm hf))
    (pairLastM_reads m ws k (pairReads_mono hm hk))
end GF2BatchTileTree.HighWindow
