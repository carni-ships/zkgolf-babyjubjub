import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD


section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec

/-- Drop the final paired channel while retaining the preceding pairs. -/
def pairPrefix : (ws : List ℕ) → PairVec (ws ++ [31]) → PairVec ws
  | [], _ => .nil
  | _ :: ws, .cons m f rest => .cons m f (pairPrefix ws rest)

/-- The Mersenne half of the final channel is retained. -/
def pairLastM : (ws : List ℕ) → PairVec (ws ++ [31]) → Word 31
  | [], .cons m _ _ => m
  | _ :: ws, .cons _ _ rest => pairLastM ws rest

theorem pairPrefix_affine : ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
    PairAffine v → PairAffine (pairPrefix ws v)
  | [], _, _ => trivial
  | _ :: ws, .cons _ _ rest, h => ⟨h.1, h.2.1, pairPrefix_affine ws rest h.2.2⟩

theorem pairLastM_affine : ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
    PairAffine v → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW (pairLastM ws v)
  | [], .cons _ _ _, h => h.1
  | _ :: ws, .cons _ _ rest, h => pairLastM_affine ws rest h.2.2

theorem pairPrefix_reads (n : ℕ) : ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
    PairReads n v → PairReads n (pairPrefix ws v)
  | [], _, _ => trivial
  | _ :: ws, .cons _ _ rest, h => ⟨h.1, h.2.1, pairPrefix_reads n ws rest h.2.2⟩

theorem pairLastM_reads (n : ℕ) : ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
    PairReads n v → ReadsW n (pairLastM ws v)
  | [], .cons _ _ _, h => h.1
  | _ :: ws, .cons _ _ rest, h => pairLastM_reads n ws rest h.2.2

theorem pairPrefix_represents (env : Environment K) (x : ℤ) : ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
    PairRepresents env v x → PairRepresents env (pairPrefix ws v) x
  | [], _, _ => trivial
  | _ :: ws, .cons _ _ rest, h => ⟨h.1, h.2.1, pairPrefix_represents env x ws rest h.2.2⟩

theorem pairLastM_represents (env : Environment K) (x : ℤ) : ∀ (ws : List ℕ) (v : PairVec (ws ++ [31])),
    PairRepresents env v x → (wordVal env (pairLastM ws v) : ℤ) ≡ x [ZMOD (Solution.BabyJubJubScalarMulGF2.GF2RnsMod.modVal .mers 31 : ℤ)]
  | [], .cons _ _ _, h => h.1
  | _ :: ws, .cons _ _ rest, h => pairLastM_represents env x ws rest h.2.2
end GF2BatchTileTree.HighWindow

end

section


namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec

def retainedSquarePair {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ) : Circuit K Unit := do
  assertPairQuadLinZero hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias
  assertMersQuadLinZero (by decide) (some (pairLastM ws a, none)) []
    [pairLastM ws d, pairLastM ws e, pairLastM ws f] (pairLastM ws k) q bias

theorem retainedSquarePair_sound (env : Environment K) {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias va vd ve vf vk : ℤ)
    (ha : PairRepresents env a va) (hd : PairRepresents env d vd)
    (he : PairRepresents env e ve) (hf : PairRepresents env f vf)
    (hk : PairRepresents env k vk) :
    soundJudge env (retainedSquarePair hws a d e f k q bias) (fun _ =>
      (∀ m ∈ pairModList ws, (m : ℤ) ∣ va * va - vd - ve - vf - (q : ℤ) * vk + bias) ∧
      (modVal .mers 31 : ℤ) ∣ va * va - vd - ve - vf - (q : ℤ) * vk + bias) := by
  unfold retainedSquarePair
  refine soundJudge.bind (assertPairQuadLinZero_sound env hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias
    (va * va) vk [] [vd, ve, vf] ?_ ?_ ?_ (pairPrefix_represents env vk ws k hk)) fun _ hp => ?_
  · exact ⟨va, pairPrefix_represents env va ws a ha, rfl⟩
  · exact .nil
  · exact .cons (pairPrefix_represents env vd ws d hd)
      (.cons (pairPrefix_represents env ve ws e he) (.cons (pairPrefix_represents env vf ws f hf) .nil))
  refine soundJudge.weaken (assertMersQuadLinZero_sound env (by decide)
    (some (pairLastM ws a, none)) [] [pairLastM ws d, pairLastM ws e, pairLastM ws f]
    (pairLastM ws k) q bias (va * va) vk [] [vd, ve, vf]
    ⟨va, pairLastM_represents env va ws a ha, rfl⟩ .nil
    (.cons (pairLastM_represents env vd ws d hd)
      (.cons (pairLastM_represents env ve ws e he) (.cons (pairLastM_represents env vf ws f hf) .nil)))
    (pairLastM_represents env vk ws k hk)) fun _ hm => ?_
  simp only [List.sum_nil, List.sum_cons] at hp hm
  constructor
  · intro m hmem; convert hp m hmem using 1 <;> ring
  · convert hm using 1 <;> ring

theorem retainedSquarePair_complete (env : ProverEnvironment K) {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias va vd ve vf vk : ℤ)
    (ha : PairRepresents env.toEnvironment a va) (hd : PairRepresents env.toEnvironment d vd)
    (he : PairRepresents env.toEnvironment e ve) (hf : PairRepresents env.toEnvironment f vf)
    (hk : PairRepresents env.toEnvironment k vk)
    (hz : va * va - vd - ve - vf - (q : ℤ) * vk + bias = 0) :
    completeJudge env (retainedSquarePair hws a d e f k q bias) (fun _ => True) := by
  unfold retainedSquarePair
  have hz' : va * va + ([] : List ℤ).sum - [vd, ve, vf].sum - (q : ℤ) * vk + bias = 0 := by
    simp only [List.sum_nil, List.sum_cons]; linarith
  refine completeJudge.bind (assertPairQuadLinZero_complete env hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias
    (va * va) vk [] [vd, ve, vf] ?_ ?_ ?_ (pairPrefix_represents env.toEnvironment vk ws k hk) hz') fun _ _ => ?_
  · exact ⟨va, pairPrefix_represents env.toEnvironment va ws a ha, rfl⟩
  · exact .nil
  · exact .cons (pairPrefix_represents env.toEnvironment vd ws d hd)
      (.cons (pairPrefix_represents env.toEnvironment ve ws e he) (.cons (pairPrefix_represents env.toEnvironment vf ws f hf) .nil))
  exact assertMersQuadLinZero_complete env (by decide)
    (some (pairLastM ws a, none)) [] [pairLastM ws d, pairLastM ws e, pairLastM ws f]
    (pairLastM ws k) q bias (va * va) vk [] [vd, ve, vf]
    ⟨va, pairLastM_represents env.toEnvironment va ws a ha, rfl⟩ .nil
    (.cons (pairLastM_represents env.toEnvironment vd ws d hd)
      (.cons (pairLastM_represents env.toEnvironment ve ws e he) (.cons (pairLastM_represents env.toEnvironment vf ws f hf) .nil)))
    (pairLastM_represents env.toEnvironment vk ws k hk) hz'

theorem retainedSquarePair_cost {ws : List ℕ} (hws : AllPos ws)
    (a d e f k : PairVec (ws ++ [31])) (q : ℕ) (bias : ℤ) :
    CostIs (retainedSquarePair hws a d e f k q bias)
      (assertPairQuadLinZeroCost ws .sqr 0 3 q bias +
       assertMersQuadLinZeroCost 31 .sqr 0 3 q bias) := by
  unfold retainedSquarePair
  exact CostIs.bind (assertPairQuadLinZero_cost hws (.sqr (pairPrefix ws a)) []
    [pairPrefix ws d, pairPrefix ws e, pairPrefix ws f] (pairPrefix ws k) q bias) fun _ =>
    assertMersQuadLinZero_cost (by decide) (some (pairLastM ws a, none)) []
      [pairLastM ws d, pairLastM ws e, pairLastM ws f] (pairLastM ws k) q bias

end GF2BatchTileTree.HighWindow

end
