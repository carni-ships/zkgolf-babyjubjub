import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
import Solution.BabyJubJubScalarMulGF2.GF2RnsVec
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.NineRowOffset
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsMul NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! Constant right/left subtraction on RNS vectors, using the constant operand
    to replace `fermSubOpt` (`2w+2`) by a single Fermat row evaluation (`2w`). -/

def tagUVal : ℕ := 16844677244244390442524007062882072103043144410301043074654172183949743209193
def tagVVal : ℕ := 19553075982901636850519498366719937102255167747525213524582543231311411567050

def subFermBias (w c : ℕ) : ℤ := 1 + ((c % (2 ^ w + 1) : ℕ) : ℤ)
def leftFermBias (w c : ℕ) : ℤ := -2 - (c : ℤ)

def constSumW : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + constSumW ws

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

theorem constSumW_pairWs : constSumW pairWs = 184 := by decide
theorem constSumW_fermWs : constSumW fermWs = 132 := by decide

theorem biasPadRows_pow2_len_le (w : ℕ) (bias : ℤ) :
    (biasPadRows .pow2 w 1 bias).length ≤ 1 := by
  unfold biasPadRows
  dsimp only
  by_cases h : (-bias) % (modVal .pow2 w : ℤ) = 0 <;> simp [h]

theorem biasPadRows_mers_len_le (w : ℕ) (bias : ℤ) :
    (biasPadRows .mers w 1 bias).length ≤ 1 := by
  unfold biasPadRows
  dsimp only
  by_cases h : (-bias) % (modVal .mers w : ℤ) = 0 <;> simp [h]

theorem evalPow2Rows_one_cost (w : ℕ) (bias : ℤ) :
    evalPow2RowsCost w 1 bias = (⟨w, w⟩ : Count) := by
  have h := biasPadRows_pow2_len_le w bias
  unfold evalPow2RowsCost
  dsimp only
  set n := 1 + (biasPadRows .pow2 w 1 bias).length
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with h | h <;> simp [h]

theorem evalPow2Rows_one_elab (w : ℕ) (bias : ℤ) :
    evalPow2RowsElab w 1 bias = w := by
  have h := biasPadRows_pow2_len_le w bias
  unfold evalPow2RowsElab
  dsimp only
  set n := 1 + (biasPadRows .pow2 w 1 bias).length
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with h | h <;> simp [h]

theorem evalMersRows_one_cost (w : ℕ) (bias : ℤ) :
    evalMersRowsCost w 1 bias = (⟨w, w⟩ : Count) := by
  have h := biasPadRows_mers_len_le w bias
  unfold evalMersRowsCost
  dsimp only
  set n := 1 + (biasPadRows .mers w 1 bias).length
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with h | h <;> simp [h]

theorem evalMersRows_one_elab (w : ℕ) (bias : ℤ) :
    evalMersRowsElab w 1 bias = w := by
  have h := biasPadRows_mers_len_le w bias
  unfold evalMersRowsElab
  dsimp only
  set n := 1 + (biasPadRows .mers w 1 bias).length
  have hn : n = 1 ∨ n = 2 := by omega
  rcases hn with h | h <;> simp [h]

theorem evalFermRows_sub_offset_cost_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (subFermBias w offset) = (⟨2 * w, 2 * w⟩ : Count) ∧
    evalFermRowsElab w 2 (subFermBias w offset) = 2 * w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalFermRows_sub_tagU_cost_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (subFermBias w tagUVal) = (⟨2 * w, 2 * w⟩ : Count) ∧
    evalFermRowsElab w 2 (subFermBias w tagUVal) = 2 * w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalFermRows_sub_tagV_cost_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (subFermBias w tagVVal) = (⟨2 * w, 2 * w⟩ : Count) ∧
    evalFermRowsElab w 2 (subFermBias w tagVVal) = 2 * w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalFermRows_left_tagU_cost_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (leftFermBias w tagUVal) = (⟨2 * w, 2 * w⟩ : Count) ∧
    evalFermRowsElab w 2 (leftFermBias w tagUVal) = 2 * w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalFermRows_sub_offset_cost (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (subFermBias w offset) = (⟨2 * w, 2 * w⟩ : Count) :=
  (evalFermRows_sub_offset_cost_elab w hw).1
theorem evalFermRows_sub_offset_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsElab w 2 (subFermBias w offset) = 2 * w :=
  (evalFermRows_sub_offset_cost_elab w hw).2
theorem evalFermRows_sub_tagU_cost (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (subFermBias w tagUVal) = (⟨2 * w, 2 * w⟩ : Count) :=
  (evalFermRows_sub_tagU_cost_elab w hw).1
theorem evalFermRows_sub_tagU_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsElab w 2 (subFermBias w tagUVal) = 2 * w :=
  (evalFermRows_sub_tagU_cost_elab w hw).2
theorem evalFermRows_sub_tagV_cost (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (subFermBias w tagVVal) = (⟨2 * w, 2 * w⟩ : Count) :=
  (evalFermRows_sub_tagV_cost_elab w hw).1
theorem evalFermRows_sub_tagV_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsElab w 2 (subFermBias w tagVVal) = 2 * w :=
  (evalFermRows_sub_tagV_cost_elab w hw).2
theorem evalFermRows_left_tagU_cost (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (leftFermBias w tagUVal) = (⟨2 * w, 2 * w⟩ : Count) :=
  (evalFermRows_left_tagU_cost_elab w hw).1
theorem evalFermRows_left_tagU_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsElab w 2 (leftFermBias w tagUVal) = 2 * w :=
  (evalFermRows_left_tagU_cost_elab w hw).2

private theorem nat_mod_cast_modEq (a m : ℕ) :
    ((a % m : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.ModEq, Int.natCast_mod]
  exact Int.emod_emod (a : ℤ) (m : ℤ)

private theorem subFermBias_cast {w c : ℕ} :
    (subFermBias w c : ℤ) = 1 + ((c % (2 ^ w + 1) : ℕ) : ℤ) := rfl

private theorem leftFermBias_cast {w c : ℕ} :
    (leftFermBias w c : ℤ) = -2 - (c : ℤ) := rfl

theorem evalFermRows_sub_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) (c : ℕ) :
    soundJudge env (evalFermRows (fermPosRows af) (subFermBias w c))
      (fun out => (wordVal env out : ℤ) ≡ (wordVal env af : ℤ) - (c : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.weaken (evalFermRows_sound env hw (fermPosRows af) (subFermBias w c)) ?_
  intro out h
  have hpos := listWordSum_fermPosRows env hw af
  have hmod := nat_mod_cast_modEq c (2 ^ w + 1)
  have hbias : (subFermBias w c : ℤ) = 1 + ((c % (2 ^ w + 1) : ℕ) : ℤ) := rfl
  have hstep : (wordVal env out : ℤ) ≡
      ((wordVal env af : ℤ) + 1) - (subFermBias w c) [ZMOD (modVal .ferm w : ℤ)] :=
    h.trans (Int.ModEq.sub_right (subFermBias w c) hpos)
  have hsum : ((wordVal env af : ℤ) + 1) - (subFermBias w c) =
      (wordVal env af : ℤ) - ((c % (2 ^ w + 1) : ℕ) : ℤ) := by
    rw [hbias]; ring
  rw [hsum] at hstep
  have hmod' : ((c % (2 ^ w + 1) : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    simpa only [show modVal .ferm w = 2 ^ w + 1 by rfl] using hmod
  exact hstep.trans (Int.ModEq.sub_left _ hmod')

theorem evalFermRows_sub_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) (c : ℕ) :
    completeJudge env (evalFermRows (fermPosRows af) (subFermBias w c))
      (fun out => (wordVal env.toEnvironment out : ℤ) ≡ (wordVal env.toEnvironment af : ℤ) - (c : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.weaken (evalFermRows_complete env hw (fermPosRows af) (subFermBias w c)) ?_
  intro out h
  have hpos := listWordSum_fermPosRows env.toEnvironment hw af
  have hmod := nat_mod_cast_modEq c (2 ^ w + 1)
  have hbias : (subFermBias w c : ℤ) = 1 + ((c % (2 ^ w + 1) : ℕ) : ℤ) := rfl
  have hstep : (wordVal env.toEnvironment out : ℤ) ≡
      ((wordVal env.toEnvironment af : ℤ) + 1) - (subFermBias w c) [ZMOD (modVal .ferm w : ℤ)] :=
    h.trans (Int.ModEq.sub_right (subFermBias w c) hpos)
  have hsum : ((wordVal env.toEnvironment af : ℤ) + 1) - (subFermBias w c) =
      (wordVal env.toEnvironment af : ℤ) - ((c % (2 ^ w + 1) : ℕ) : ℤ) := by
    rw [hbias]; ring
  rw [hsum] at hstep
  have hmod' : ((c % (2 ^ w + 1) : ℕ) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    simpa only [show modVal .ferm w = 2 ^ w + 1 by rfl] using hmod
  exact hstep.trans (Int.ModEq.sub_left _ hmod')

theorem evalFermRows_left_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (bf : Word (w + 1)) (c : ℕ) :
    soundJudge env (evalFermRows (fermNegRows bf) (leftFermBias w c))
      (fun out => (wordVal env out : ℤ) ≡ (c : ℤ) - (wordVal env bf : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.weaken (evalFermRows_sound env hw (fermNegRows bf) (leftFermBias w c)) ?_
  intro out h
  have hneg := listWordSum_fermNegRows env hw bf
  have hstep : (wordVal env out : ℤ) ≡
      (-(wordVal env bf : ℤ) - 2) - (leftFermBias w c) [ZMOD (modVal .ferm w : ℤ)] :=
    h.trans (Int.ModEq.sub_right (leftFermBias w c) hneg)
  have hsum : (-(wordVal env bf : ℤ) - 2) - (leftFermBias w c) =
      (c : ℤ) - (wordVal env bf : ℤ) := by
    rw [leftFermBias_cast]; ring
  rwa [hsum] at hstep

theorem evalFermRows_left_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (bf : Word (w + 1)) (c : ℕ) :
    completeJudge env (evalFermRows (fermNegRows bf) (leftFermBias w c))
      (fun out => (wordVal env.toEnvironment out : ℤ) ≡ (c : ℤ) - (wordVal env.toEnvironment bf : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.weaken (evalFermRows_complete env hw (fermNegRows bf) (leftFermBias w c)) ?_
  intro out h
  have hneg := listWordSum_fermNegRows env.toEnvironment hw bf
  have hstep : (wordVal env.toEnvironment out : ℤ) ≡
      (-(wordVal env.toEnvironment bf : ℤ) - 2) - (leftFermBias w c) [ZMOD (modVal .ferm w : ℤ)] :=
    h.trans (Int.ModEq.sub_right (leftFermBias w c) hneg)
  have hsum : (-(wordVal env.toEnvironment bf : ℤ) - 2) - (leftFermBias w c) =
      (c : ℤ) - (wordVal env.toEnvironment bf : ℤ) := by
    rw [leftFermBias_cast]; ring
  rwa [hsum] at hstep

/-! Right constant subtraction `a - c`. -/

def pairSubRightConst : {ws : List ℕ} → AllPos ws → (c : ℕ) → PairVec ws → Circuit K (PairVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons am af ar => do
      let m ← evalMersRows [am] (c : ℤ)
      let f ← evalFermRows (fermPosRows af) (subFermBias w c)
      let rest ← pairSubRightConst (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar
      pure (PairVec.cons m f rest)

def fermSubRightConst : {ws : List ℕ} → AllPos ws → (c : ℕ) → FermVec ws → Circuit K (FermVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons af ar => do
      let f ← evalFermRows (fermPosRows af) (subFermBias w c)
      let rest ← fermSubRightConst (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar
      pure (FermVec.cons f rest)

def rnsSubRightConst (c : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2Rows [a.p2] (c : ℤ)
  let pairs ← pairSubRightConst pairWs_pos c a.pairs
  let ferms ← fermSubRightConst fermWs_pos c a.ferms
  return ⟨p2, pairs, ferms⟩

theorem pairSubRightConst_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (hcost : ∀ w ∈ ws, evalMersRowsCost w 1 (c : ℤ) = (⟨w, w⟩ : Count) ∧
      evalFermRowsCost w 2 (subFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (a : PairVec ws),
    CostIs (pairSubRightConst hws c a) ⟨3 * constSumW ws, 3 * constSumW ws⟩
  | [], _, _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, hcost, .cons am af ar => by
    unfold pairSubRightConst
    have hw := hcost w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalMersRows_cost [am] (c : ℤ)) fun m =>
      CostIs.bind (evalFermRows_cost (fermPosRows af) (subFermBias w c)) fun f =>
      CostIs.bind (pairSubRightConst_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => hcost u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      CostIs.pure (PairVec.cons m f rest)) ?_
    simp only [fermPosRows, List.length_singleton, List.length_cons, List.length_nil, hw.1, hw.2, constSumW, count_add_zero, count_add_mk]
    congr 1 <;> ring

theorem pairSubRightConst_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (helab : ∀ w ∈ ws, evalMersRowsElab w 1 (c : ℤ) = w ∧
      evalFermRowsElab w 2 (subFermBias w c) = 2 * w)
    (a : PairVec ws),
    ElabSpec (pairSubRightConst hws c a) (3 * constSumW ws)
  | [], _, _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, helab, .cons am af ar => by
    unfold pairSubRightConst
    have hw := helab w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalMersRows_elab [am] (c : ℤ)) fun m =>
      ElabSpec.bind (evalFermRows_elab (fermPosRows af) (subFermBias w c)) fun f =>
      ElabSpec.bind (pairSubRightConst_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => helab u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      ElabSpec.pure (PairVec.cons m f rest)).eq ?_
    simp only [fermPosRows, List.length_singleton, List.length_cons, List.length_nil, hw.1, hw.2, constSumW]
    ring

theorem fermSubRightConst_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (hcost : ∀ w ∈ ws, evalFermRowsCost w 2 (subFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (a : FermVec ws),
    CostIs (fermSubRightConst hws c a) ⟨2 * constSumW ws, 2 * constSumW ws⟩
  | [], _, _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, hcost, .cons af ar => by
    unfold fermSubRightConst
    have hw := hcost w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalFermRows_cost (fermPosRows af) (subFermBias w c)) fun f =>
      CostIs.bind (fermSubRightConst_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => hcost u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      CostIs.pure (FermVec.cons f rest)) ?_
    simp only [fermPosRows, List.length_cons, List.length_nil, hw, constSumW, count_add_zero, count_add_mk]
    congr 1 <;> ring

theorem fermSubRightConst_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (helab : ∀ w ∈ ws, evalFermRowsElab w 2 (subFermBias w c) = 2 * w)
    (a : FermVec ws),
    ElabSpec (fermSubRightConst hws c a) (2 * constSumW ws)
  | [], _, _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, helab, .cons af ar => by
    unfold fermSubRightConst
    have hw := helab w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalFermRows_elab (fermPosRows af) (subFermBias w c)) fun f =>
      ElabSpec.bind (fermSubRightConst_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => helab u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      ElabSpec.pure (FermVec.cons f rest)).eq ?_
    simp only [fermPosRows, List.length_cons, List.length_nil, hw, constSumW]
    ring

theorem rnsSubRightConst_cost (c : ℕ)
    (hcost : ∀ w ∈ pairWs, evalFermRowsCost w 2 (subFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (hfcost : ∀ w ∈ fermWs, evalFermRowsCost w 2 (subFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (a : RnsVal) :
    CostIs (rnsSubRightConst c a) ⟨848, 848⟩ := by
  unfold rnsSubRightConst
  have hpc : ∀ w ∈ pairWs, evalMersRowsCost w 1 (c : ℤ) = (⟨w, w⟩ : Count) ∧
      evalFermRowsCost w 2 (subFermBias w c) = (⟨2 * w, 2 * w⟩ : Count) :=
    fun w hw => ⟨evalMersRows_one_cost w _, hcost w hw⟩
  refine costIs_eq (CostIs.bind (evalPow2Rows_cost [a.p2] (c : ℤ)) fun p2 =>
    CostIs.bind (pairSubRightConst_cost pairWs_pos c hpc a.pairs) fun pairs =>
    CostIs.bind (fermSubRightConst_cost fermWs_pos c hfcost a.ferms) fun ferms =>
    CostIs.pure (⟨p2, pairs, ferms⟩ : RnsVal)) ?_
  rw [constSumW_pairWs, constSumW_fermWs]
  simp only [List.length_singleton, evalPow2Rows_one_cost]
  decide

theorem rnsSubRightConst_elab (c : ℕ)
    (helab : ∀ w ∈ pairWs, evalFermRowsElab w 2 (subFermBias w c) = 2 * w)
    (hfelab : ∀ w ∈ fermWs, evalFermRowsElab w 2 (subFermBias w c) = 2 * w)
    (a : RnsVal) :
    ElabSpec (rnsSubRightConst c a) 848 := by
  unfold rnsSubRightConst
  have hpe : ∀ w ∈ pairWs, evalMersRowsElab w 1 (c : ℤ) = w ∧
      evalFermRowsElab w 2 (subFermBias w c) = 2 * w :=
    fun w hw => ⟨evalMersRows_one_elab w _, helab w hw⟩
  refine (ElabSpec.bind (evalPow2Rows_elab [a.p2] (c : ℤ)) fun p2 =>
    ElabSpec.bind (pairSubRightConst_elab pairWs_pos c hpe a.pairs) fun pairs =>
    ElabSpec.bind (fermSubRightConst_elab fermWs_pos c hfelab a.ferms) fun ferms =>
    ElabSpec.pure (⟨p2, pairs, ferms⟩ : RnsVal)).eq ?_
  rw [constSumW_pairWs, constSumW_fermWs]
  simp only [List.length_singleton, evalPow2Rows_one_elab]
  decide

theorem pairSubRightConst_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va →
      soundJudge env (pairSubRightConst hws c a) (fun out => PairRepresents env out (va - (c : ℤ)))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, va, ha => by
    unfold pairSubRightConst
    refine soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) [am] (c : ℤ)) fun m hm => ?_
    refine soundJudge.bind (evalFermRows_sub_sound env (hws w (List.mem_cons_self ..)) af c) fun f hf => ?_
    refine soundJudge.bind (pairSubRightConst_sound env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply soundJudge.pure
    have hms : listWordSum env [am] = (wordVal env am : ℤ) := by simp only [listWordSum, add_zero]
    refine ⟨hm.trans (by rw [hms]; exact Int.ModEq.sub_right (c : ℤ) ha.1), hf.trans (Int.ModEq.sub_right (c : ℤ) ha.2.1), hr⟩

theorem pairSubRightConst_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairSubRightConst hws c a) (fun out => PairRepresents env.toEnvironment out (va - (c : ℤ)))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, va, ha => by
    unfold pairSubRightConst
    refine completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) [am] (c : ℤ)) fun m hm => ?_
    refine completeJudge.bind (evalFermRows_sub_complete env (hws w (List.mem_cons_self ..)) af c) fun f hf => ?_
    refine completeJudge.bind (pairSubRightConst_complete env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply completeJudge.pure
    have hms : listWordSum env.toEnvironment [am] = (wordVal env.toEnvironment am : ℤ) := by simp only [listWordSum, add_zero]
    refine ⟨hm.trans (by rw [hms]; exact Int.ModEq.sub_right (c : ℤ) ha.1), hf.trans (Int.ModEq.sub_right (c : ℤ) ha.2.1), hr⟩

theorem fermSubRightConst_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va →
      soundJudge env (fermSubRightConst hws c a) (fun out => FermRepresents env out (va - (c : ℤ)))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, va, ha => by
    unfold fermSubRightConst
    refine soundJudge.bind (evalFermRows_sub_sound env (hws w (List.mem_cons_self ..)) af c) fun f hf => ?_
    refine soundJudge.bind (fermSubRightConst_sound env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply soundJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_right (c : ℤ) ha.1), hr⟩

theorem fermSubRightConst_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermSubRightConst hws c a) (fun out => FermRepresents env.toEnvironment out (va - (c : ℤ)))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, va, ha => by
    unfold fermSubRightConst
    refine completeJudge.bind (evalFermRows_sub_complete env (hws w (List.mem_cons_self ..)) af c) fun f hf => ?_
    refine completeJudge.bind (fermSubRightConst_complete env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply completeJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_right (c : ℤ) ha.1), hr⟩

theorem rnsSubRightConst_sound (env : Environment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSubRightConst c a) (fun out => RnsRepresents env out (va - (c : ℤ))) := by
  unfold rnsSubRightConst
  refine soundJudge.bind (evalPow2Rows_sound env pow2W_pos [a.p2] (c : ℤ)) fun p2 hp2 => ?_
  refine soundJudge.bind (pairSubRightConst_sound env c pairWs_pos ha.2.1) fun pairs hpairs => ?_
  refine soundJudge.bind (fermSubRightConst_sound env c fermWs_pos ha.2.2) fun ferms hferms => ?_
  apply soundJudge.pure
  have hps : listWordSum env [a.p2] = (wordVal env a.p2 : ℤ) := by simp only [listWordSum, add_zero]
  exact ⟨hp2.trans (by rw [hps]; exact Int.ModEq.sub_right (c : ℤ) ha.1), hpairs, hferms⟩

theorem rnsSubRightConst_complete (env : ProverEnvironment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSubRightConst c a) (fun out => RnsRepresents env.toEnvironment out (va - (c : ℤ))) := by
  unfold rnsSubRightConst
  refine completeJudge.bind (evalPow2Rows_complete env pow2W_pos [a.p2] (c : ℤ)) fun p2 hp2 => ?_
  refine completeJudge.bind (pairSubRightConst_complete env c pairWs_pos ha.2.1) fun pairs hpairs => ?_
  refine completeJudge.bind (fermSubRightConst_complete env c fermWs_pos ha.2.2) fun ferms hferms => ?_
  apply completeJudge.pure
  have hps : listWordSum env.toEnvironment [a.p2] = (wordVal env.toEnvironment a.p2 : ℤ) := by simp only [listWordSum, add_zero]
  exact ⟨hp2.trans (by rw [hps]; exact Int.ModEq.sub_right (c : ℤ) ha.1), hpairs, hferms⟩

theorem pairSubRightConst_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairSubRightConst hws c a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, ha => by
    unfold pairSubRightConst
    refine Checked.bind (evalMersRows_checked [am] (c : ℤ) fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact (ha h).1) fun m hm => ?_
    refine Checked.bind (evalFermRows_checked (fermPosRows af) (subFermBias w c)
      (fun h x hx => affine_fermPosRows (ha h).2.1 x hx)) fun f hf => ?_
    refine Checked.bind (pairSubRightConst_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2.2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

theorem fermSubRightConst_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermSubRightConst hws c a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, ha => by
    unfold fermSubRightConst
    refine Checked.bind (evalFermRows_checked (fermPosRows af) (subFermBias w c)
      (fun h x hx => affine_fermPosRows (ha h).1 x hx)) fun f hf => ?_
    refine Checked.bind (fermSubRightConst_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hf h, hr h⟩

theorem pairSubRightConst_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairSubRightConst hws c a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, ha => by
    unfold pairSubRightConst
    refine Safe.bind (evalMersRows_safe [am] (c : ℤ) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact ha.1) fun _ hm1 m hm => ?_
    refine Safe.bind (evalFermRows_safe (fermPosRows af) (subFermBias w c)
      (fun x hx => reads_fermPosRows (ha.2.1.mono hm1) x hx)) fun _ hm2 f hf => ?_
    refine Safe.bind (pairSubRightConst_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest => ?_
    apply Safe.pure
    intro _ hm4
    exact ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
      fun i hi => (hf i hi).mono (le_trans hm3 hm4),
      pairReads_mono hm4 hrest⟩

theorem fermSubRightConst_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermSubRightConst hws c a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, ha => by
    unfold fermSubRightConst
    refine Safe.bind (evalFermRows_safe (fermPosRows af) (subFermBias w c)
      (fun x hx => reads_fermPosRows ha.1 x hx)) fun _ hm1 f hf => ?_
    refine Safe.bind (fermSubRightConst_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest => ?_
    apply Safe.pure
    intro _ hm3
    exact ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem rnsSubRightConst_checked {aff : Prop} (c : ℕ) {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsSubRightConst c a) RnsAffine := by
  unfold rnsSubRightConst
  refine Checked.bind (evalPow2Rows_checked [a.p2] (c : ℤ) fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact (ha h).1) fun p2 hp2 => ?_
  refine Checked.bind (pairSubRightConst_checked c pairWs_pos (fun h => (ha h).2.1)) fun pairs hpairs => ?_
  refine Checked.bind (fermSubRightConst_checked c fermWs_pos (fun h => (ha h).2.2)) fun ferms hferms => ?_
  exact Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsSubRightConst_safe {n : ℕ} (c : ℕ) {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsSubRightConst c a) (fun m v => RnsReads m v) := by
  unfold rnsSubRightConst
  refine Safe.bind (evalPow2Rows_safe [a.p2] (c : ℤ) fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact ha.1) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (pairSubRightConst_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs => ?_
  refine Safe.bind (fermSubRightConst_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms => ?_
  apply Safe.pure
  intro _ hm4
  exact ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
    pairReads_mono (le_trans hm3 hm4) hpairs, fermReads_mono hm4 hferms⟩

/-! Left constant subtraction `c - a`. -/

def pairSubLeftConst : {ws : List ℕ} → AllPos ws → (c : ℕ) → PairVec ws → Circuit K (PairVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons bm bf br => do
      let m ← evalMersRows [notWord bm] (-(c : ℤ))
      let f ← evalFermRows (fermNegRows bf) (leftFermBias w c)
      let rest ← pairSubLeftConst (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br
      pure (PairVec.cons m f rest)

def fermSubLeftConst : {ws : List ℕ} → AllPos ws → (c : ℕ) → FermVec ws → Circuit K (FermVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons bf br => do
      let f ← evalFermRows (fermNegRows bf) (leftFermBias w c)
      let rest ← fermSubLeftConst (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br
      pure (FermVec.cons f rest)

def rnsSubLeftConst (c : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2Rows [notWord a.p2] (-1 - (c : ℤ))
  let pairs ← pairSubLeftConst pairWs_pos c a.pairs
  let ferms ← fermSubLeftConst fermWs_pos c a.ferms
  return ⟨p2, pairs, ferms⟩

theorem pairSubLeftConst_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (hcost : ∀ w ∈ ws, evalMersRowsCost w 1 (-(c : ℤ)) = (⟨w, w⟩ : Count) ∧
      evalFermRowsCost w 2 (leftFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (a : PairVec ws),
    CostIs (pairSubLeftConst hws c a) ⟨3 * constSumW ws, 3 * constSumW ws⟩
  | [], _, _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, hcost, .cons bm bf br => by
    unfold pairSubLeftConst
    have hw := hcost w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalMersRows_cost [notWord bm] (-(c : ℤ))) fun m =>
      CostIs.bind (evalFermRows_cost (fermNegRows bf) (leftFermBias w c)) fun f =>
      CostIs.bind (pairSubLeftConst_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => hcost u (List.mem_cons_of_mem w hu)) br) fun rest =>
      CostIs.pure (PairVec.cons m f rest)) ?_
    simp only [fermNegRows, List.length_singleton, List.length_cons, List.length_nil, hw.1, hw.2, constSumW, count_add_zero, count_add_mk]
    congr 1 <;> ring

theorem pairSubLeftConst_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (helab : ∀ w ∈ ws, evalMersRowsElab w 1 (-(c : ℤ)) = w ∧
      evalFermRowsElab w 2 (leftFermBias w c) = 2 * w)
    (a : PairVec ws),
    ElabSpec (pairSubLeftConst hws c a) (3 * constSumW ws)
  | [], _, _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, helab, .cons bm bf br => by
    unfold pairSubLeftConst
    have hw := helab w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalMersRows_elab [notWord bm] (-(c : ℤ))) fun m =>
      ElabSpec.bind (evalFermRows_elab (fermNegRows bf) (leftFermBias w c)) fun f =>
      ElabSpec.bind (pairSubLeftConst_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => helab u (List.mem_cons_of_mem w hu)) br) fun rest =>
      ElabSpec.pure (PairVec.cons m f rest)).eq ?_
    simp only [fermNegRows, List.length_singleton, List.length_cons, List.length_nil, hw.1, hw.2, constSumW]
    ring

theorem fermSubLeftConst_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (hcost : ∀ w ∈ ws, evalFermRowsCost w 2 (leftFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (a : FermVec ws),
    CostIs (fermSubLeftConst hws c a) ⟨2 * constSumW ws, 2 * constSumW ws⟩
  | [], _, _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, hcost, .cons bf br => by
    unfold fermSubLeftConst
    have hw := hcost w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalFermRows_cost (fermNegRows bf) (leftFermBias w c)) fun f =>
      CostIs.bind (fermSubLeftConst_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => hcost u (List.mem_cons_of_mem w hu)) br) fun rest =>
      CostIs.pure (FermVec.cons f rest)) ?_
    simp only [fermNegRows, List.length_cons, List.length_nil, hw, constSumW, count_add_zero, count_add_mk]
    congr 1 <;> ring

theorem fermSubLeftConst_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (helab : ∀ w ∈ ws, evalFermRowsElab w 2 (leftFermBias w c) = 2 * w)
    (a : FermVec ws),
    ElabSpec (fermSubLeftConst hws c a) (2 * constSumW ws)
  | [], _, _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, helab, .cons bf br => by
    unfold fermSubLeftConst
    have hw := helab w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalFermRows_elab (fermNegRows bf) (leftFermBias w c)) fun f =>
      ElabSpec.bind (fermSubLeftConst_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c
        (fun u hu => helab u (List.mem_cons_of_mem w hu)) br) fun rest =>
      ElabSpec.pure (FermVec.cons f rest)).eq ?_
    simp only [fermNegRows, List.length_cons, List.length_nil, hw, constSumW]
    ring

theorem rnsSubLeftConst_cost (c : ℕ)
    (hcost : ∀ w ∈ pairWs, evalFermRowsCost w 2 (leftFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (hfcost : ∀ w ∈ fermWs, evalFermRowsCost w 2 (leftFermBias w c) = (⟨2 * w, 2 * w⟩ : Count))
    (a : RnsVal) :
    CostIs (rnsSubLeftConst c a) ⟨848, 848⟩ := by
  unfold rnsSubLeftConst
  have hpc : ∀ w ∈ pairWs, evalMersRowsCost w 1 (-(c : ℤ)) = (⟨w, w⟩ : Count) ∧
      evalFermRowsCost w 2 (leftFermBias w c) = (⟨2 * w, 2 * w⟩ : Count) :=
    fun w hw => ⟨evalMersRows_one_cost w _, hcost w hw⟩
  refine costIs_eq (CostIs.bind (evalPow2Rows_cost [notWord a.p2] (-1 - (c : ℤ))) fun p2 =>
    CostIs.bind (pairSubLeftConst_cost pairWs_pos c hpc a.pairs) fun pairs =>
    CostIs.bind (fermSubLeftConst_cost fermWs_pos c hfcost a.ferms) fun ferms =>
    CostIs.pure (⟨p2, pairs, ferms⟩ : RnsVal)) ?_
  rw [constSumW_pairWs, constSumW_fermWs]
  simp only [List.length_singleton, evalPow2Rows_one_cost]
  decide

theorem rnsSubLeftConst_elab (c : ℕ)
    (helab : ∀ w ∈ pairWs, evalFermRowsElab w 2 (leftFermBias w c) = 2 * w)
    (hfelab : ∀ w ∈ fermWs, evalFermRowsElab w 2 (leftFermBias w c) = 2 * w)
    (a : RnsVal) :
    ElabSpec (rnsSubLeftConst c a) 848 := by
  unfold rnsSubLeftConst
  have hpe : ∀ w ∈ pairWs, evalMersRowsElab w 1 (-(c : ℤ)) = w ∧
      evalFermRowsElab w 2 (leftFermBias w c) = 2 * w :=
    fun w hw => ⟨evalMersRows_one_elab w _, helab w hw⟩
  refine (ElabSpec.bind (evalPow2Rows_elab [notWord a.p2] (-1 - (c : ℤ))) fun p2 =>
    ElabSpec.bind (pairSubLeftConst_elab pairWs_pos c hpe a.pairs) fun pairs =>
    ElabSpec.bind (fermSubLeftConst_elab fermWs_pos c hfelab a.ferms) fun ferms =>
    ElabSpec.pure (⟨p2, pairs, ferms⟩ : RnsVal)).eq ?_
  rw [constSumW_pairWs, constSumW_fermWs]
  simp only [List.length_singleton, evalPow2Rows_one_elab]
  decide

theorem pairSubLeftConst_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va →
      soundJudge env (pairSubLeftConst hws c a) (fun out => PairRepresents env out ((c : ℤ) - va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons bm bf br, va, ha => by
    unfold pairSubLeftConst
    refine soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) [notWord bm] (-(c : ℤ))) fun m hm => ?_
    refine soundJudge.bind (evalFermRows_left_sound env (hws w (List.mem_cons_self ..)) bf c) fun f hf => ?_
    refine soundJudge.bind (pairSubLeftConst_sound env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply soundJudge.pure
    have hms : listWordSum env [notWord bm] = (wordVal env (notWord bm) : ℤ) := by simp only [listWordSum, add_zero]
    have hmer : (wordVal env (notWord bm) : ℤ) ≡ -(wordVal env bm : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
      wordVal_notWord_mers env bm
    have hm' : (wordVal env m : ℤ) ≡ (wordVal env (notWord bm) : ℤ) - (-(c : ℤ)) [ZMOD (modVal .mers w : ℤ)] := by
      have h := hm
      rw [hms] at h
      exact h
    have h1 : (wordVal env m : ℤ) ≡ -(wordVal env bm : ℤ) - (-(c : ℤ)) [ZMOD (modVal .mers w : ℤ)] :=
      hm'.trans (Int.ModEq.sub_right (-(c : ℤ)) hmer)
    have h1' : (wordVal env m : ℤ) ≡ (c : ℤ) - (wordVal env bm : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      convert h1 using 1 <;> ring
    exact ⟨h1'.trans (Int.ModEq.sub_left (c : ℤ) ha.1), hf.trans (Int.ModEq.sub_left (c : ℤ) ha.2.1), hr⟩

theorem pairSubLeftConst_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairSubLeftConst hws c a) (fun out => PairRepresents env.toEnvironment out ((c : ℤ) - va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons bm bf br, va, ha => by
    unfold pairSubLeftConst
    refine completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) [notWord bm] (-(c : ℤ))) fun m hm => ?_
    refine completeJudge.bind (evalFermRows_left_complete env (hws w (List.mem_cons_self ..)) bf c) fun f hf => ?_
    refine completeJudge.bind (pairSubLeftConst_complete env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply completeJudge.pure
    have hms : listWordSum env.toEnvironment [notWord bm] = (wordVal env.toEnvironment (notWord bm) : ℤ) := by simp only [listWordSum, add_zero]
    have hmer : (wordVal env.toEnvironment (notWord bm) : ℤ) ≡ -(wordVal env.toEnvironment bm : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
      wordVal_notWord_mers env.toEnvironment bm
    have hm' : (wordVal env.toEnvironment m : ℤ) ≡ (wordVal env.toEnvironment (notWord bm) : ℤ) - (-(c : ℤ)) [ZMOD (modVal .mers w : ℤ)] := by
      have h := hm
      rw [hms] at h
      exact h
    have h1 : (wordVal env.toEnvironment m : ℤ) ≡ -(wordVal env.toEnvironment bm : ℤ) - (-(c : ℤ)) [ZMOD (modVal .mers w : ℤ)] :=
      hm'.trans (Int.ModEq.sub_right (-(c : ℤ)) hmer)
    have h1' : (wordVal env.toEnvironment m : ℤ) ≡ (c : ℤ) - (wordVal env.toEnvironment bm : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      convert h1 using 1 <;> ring
    exact ⟨h1'.trans (Int.ModEq.sub_left (c : ℤ) ha.1), hf.trans (Int.ModEq.sub_left (c : ℤ) ha.2.1), hr⟩

theorem fermSubLeftConst_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va →
      soundJudge env (fermSubLeftConst hws c a) (fun out => FermRepresents env out ((c : ℤ) - va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons bf br, va, ha => by
    unfold fermSubLeftConst
    refine soundJudge.bind (evalFermRows_left_sound env (hws w (List.mem_cons_self ..)) bf c) fun f hf => ?_
    refine soundJudge.bind (fermSubLeftConst_sound env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply soundJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_left (c : ℤ) ha.1), hr⟩

theorem fermSubLeftConst_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermSubLeftConst hws c a) (fun out => FermRepresents env.toEnvironment out ((c : ℤ) - va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons bf br, va, ha => by
    unfold fermSubLeftConst
    refine completeJudge.bind (evalFermRows_left_complete env (hws w (List.mem_cons_self ..)) bf c) fun f hf => ?_
    refine completeJudge.bind (fermSubLeftConst_complete env c (fun u hu => hws u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply completeJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_left (c : ℤ) ha.1), hr⟩

theorem rnsSubLeftConst_sound (env : Environment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSubLeftConst c a) (fun out => RnsRepresents env out ((c : ℤ) - va)) := by
  unfold rnsSubLeftConst
  refine soundJudge.bind (evalPow2Rows_sound env pow2W_pos [notWord a.p2] (-1 - (c : ℤ))) fun p2 hp2 => ?_
  refine soundJudge.bind (pairSubLeftConst_sound env c pairWs_pos ha.2.1) fun pairs hpairs => ?_
  refine soundJudge.bind (fermSubLeftConst_sound env c fermWs_pos ha.2.2) fun ferms hferms => ?_
  apply soundJudge.pure
  have hps : listWordSum env [notWord a.p2] = (wordVal env (notWord a.p2) : ℤ) := by simp only [listWordSum, add_zero]
  have hnot := wordVal_notWord_pow2 env a.p2
  refine ⟨?_, hpairs, hferms⟩
  have hp' : (wordVal env p2 : ℤ) ≡ (wordVal env (notWord a.p2) : ℤ) - (-1 - (c : ℤ)) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h := hp2
    rw [hps] at h
    exact h
  have h1 : (wordVal env p2 : ℤ) ≡ -(wordVal env a.p2 : ℤ) - 1 - (-1 - (c : ℤ)) [ZMOD (modVal .pow2 pow2W : ℤ)] :=
    hp'.trans (Int.ModEq.sub_right (-1 - (c : ℤ)) hnot)
  have h1' : (wordVal env p2 : ℤ) ≡ (c : ℤ) - (wordVal env a.p2 : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    convert h1 using 1 <;> ring
  exact h1'.trans (Int.ModEq.sub_left (c : ℤ) ha.1)

theorem rnsSubLeftConst_complete (env : ProverEnvironment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSubLeftConst c a) (fun out => RnsRepresents env.toEnvironment out ((c : ℤ) - va)) := by
  unfold rnsSubLeftConst
  refine completeJudge.bind (evalPow2Rows_complete env pow2W_pos [notWord a.p2] (-1 - (c : ℤ))) fun p2 hp2 => ?_
  refine completeJudge.bind (pairSubLeftConst_complete env c pairWs_pos ha.2.1) fun pairs hpairs => ?_
  refine completeJudge.bind (fermSubLeftConst_complete env c fermWs_pos ha.2.2) fun ferms hferms => ?_
  apply completeJudge.pure
  have hps : listWordSum env.toEnvironment [notWord a.p2] = (wordVal env.toEnvironment (notWord a.p2) : ℤ) := by simp only [listWordSum, add_zero]
  have hnot := wordVal_notWord_pow2 env.toEnvironment a.p2
  refine ⟨?_, hpairs, hferms⟩
  have hp' : (wordVal env.toEnvironment p2 : ℤ) ≡ (wordVal env.toEnvironment (notWord a.p2) : ℤ) - (-1 - (c : ℤ)) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h := hp2
    rw [hps] at h
    exact h
  have h1 : (wordVal env.toEnvironment p2 : ℤ) ≡ -(wordVal env.toEnvironment a.p2 : ℤ) - 1 - (-1 - (c : ℤ)) [ZMOD (modVal .pow2 pow2W : ℤ)] :=
    hp'.trans (Int.ModEq.sub_right (-1 - (c : ℤ)) hnot)
  have h1' : (wordVal env.toEnvironment p2 : ℤ) ≡ (c : ℤ) - (wordVal env.toEnvironment a.p2 : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    convert h1 using 1 <;> ring
  exact h1'.trans (Int.ModEq.sub_left (c : ℤ) ha.1)

theorem pairSubLeftConst_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairSubLeftConst hws c a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons bm bf br, ha => by
    unfold pairSubLeftConst
    refine Checked.bind (evalMersRows_checked [notWord bm] (-(c : ℤ)) fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact affine_notWord (ha h).1) fun m hm => ?_
    refine Checked.bind (evalFermRows_checked (fermNegRows bf) (leftFermBias w c)
      (fun h x hx => affine_fermNegRows (ha h).2.1 x hx)) fun f hf => ?_
    refine Checked.bind (pairSubLeftConst_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2.2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

theorem fermSubLeftConst_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermSubLeftConst hws c a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons bf br, ha => by
    unfold fermSubLeftConst
    refine Checked.bind (evalFermRows_checked (fermNegRows bf) (leftFermBias w c)
      (fun h x hx => affine_fermNegRows (ha h).1 x hx)) fun f hf => ?_
    refine Checked.bind (fermSubLeftConst_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hf h, hr h⟩

theorem pairSubLeftConst_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairSubLeftConst hws c a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons bm bf br, ha => by
    unfold pairSubLeftConst
    refine Safe.bind (evalMersRows_safe [notWord bm] (-(c : ℤ)) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact reads_notWord ha.1) fun _ hm1 m hm => ?_
    refine Safe.bind (evalFermRows_safe (fermNegRows bf) (leftFermBias w c)
      (fun x hx => reads_fermNegRows (ha.2.1.mono hm1) x hx)) fun _ hm2 f hf => ?_
    refine Safe.bind (pairSubLeftConst_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest => ?_
    apply Safe.pure
    intro _ hm4
    exact ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
      fun i hi => (hf i hi).mono (le_trans hm3 hm4),
      pairReads_mono hm4 hrest⟩

theorem fermSubLeftConst_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermSubLeftConst hws c a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons bf br, ha => by
    unfold fermSubLeftConst
    refine Safe.bind (evalFermRows_safe (fermNegRows bf) (leftFermBias w c)
      (fun x hx => reads_fermNegRows ha.1 x hx)) fun _ hm1 f hf => ?_
    refine Safe.bind (fermSubLeftConst_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest => ?_
    apply Safe.pure
    intro _ hm3
    exact ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem rnsSubLeftConst_checked {aff : Prop} (c : ℕ) {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsSubLeftConst c a) RnsAffine := by
  unfold rnsSubLeftConst
  refine Checked.bind (evalPow2Rows_checked [notWord a.p2] (-1 - (c : ℤ)) fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact affine_notWord (ha h).1) fun p2 hp2 => ?_
  refine Checked.bind (pairSubLeftConst_checked c pairWs_pos (fun h => (ha h).2.1)) fun pairs hpairs => ?_
  refine Checked.bind (fermSubLeftConst_checked c fermWs_pos (fun h => (ha h).2.2)) fun ferms hferms => ?_
  exact Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsSubLeftConst_safe {n : ℕ} (c : ℕ) {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsSubLeftConst c a) (fun m v => RnsReads m v) := by
  unfold rnsSubLeftConst
  refine Safe.bind (evalPow2Rows_safe [notWord a.p2] (-1 - (c : ℤ)) fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    exact reads_notWord ha.1) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (pairSubLeftConst_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs => ?_
  refine Safe.bind (fermSubLeftConst_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms => ?_
  apply Safe.pure
  intro _ hm4
  exact ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
    pairReads_mono (le_trans hm3 hm4) hpairs, fermReads_mono hm4 hferms⟩

end GF2BatchTileTree
