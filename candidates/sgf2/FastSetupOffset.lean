import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Clean.Circuit.WitnessIRSugar
import Solution.BabyJubJubScalarMulGF2.FastSetupConst
import Solution.BabyJubJubScalarMulGF2.GF2MontHelpers
import Solution.BabyJubJubScalarMulGF2.GF2MontRnsStep
import Solution.BabyJubJubScalarMulGF2.GroupLaw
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
import Solution.BabyJubJubScalarMulGF2.OddGF2SetupMetadata
import Solution.BabyJubJubScalarMulGF2.TagMath
import Solution.BabyJubJubScalarMulGF2.WeierCurve
import Solution.BabyJubJubScalarMulGF2.WeierRnsStep


section


namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2MontHelpers GF2Core GF2RnsVec GF2RnsOps GF2RnsMod GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsStep NineRow
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! Constant-offset RNS addition for the setup offset, exploiting the constant operand. -/

def offsetFermBias (w : ℕ) : ℤ := 1 - ((offset % (2 ^ w + 1) : ℕ) : ℤ)
def offsetMersWord (w : ℕ) : Word w := constWord w (offset % (2 ^ w - 1))
def offsetPow2Word : Word pow2W := constWord pow2W (offset % 2 ^ pow2W)

private theorem nat_mod_cast_modEq (a m : ℕ) :
    ((a % m : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.ModEq, Int.natCast_mod]
  exact Int.emod_emod (a : ℤ) (m : ℤ)

private theorem offsetPow2Word_val (env : Environment K) :
    (wordVal env offsetPow2Word : ℤ) ≡ (offset : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  have hmod := nat_mod_cast_modEq offset (2 ^ pow2W)
  have hval : wordVal env offsetPow2Word = offset % 2 ^ pow2W := by
    rw [offsetPow2Word, wordVal_constWord, Nat.mod_mod]
  rw [hval, show modVal .pow2 pow2W = 2 ^ pow2W by rfl]
  exact hmod

private theorem offsetMersWord_val (env : Environment K) {w : ℕ} (hw : 1 ≤ w) :
    (wordVal env (offsetMersWord w) : ℤ) ≡ (offset : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hm : 0 < 2 ^ w - 1 := by
    have h2 : 2 ≤ 2 ^ w := by
      have h : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      simpa using h
    omega
  have hlt : offset % (2 ^ w - 1) < 2 ^ w := by
    have h := Nat.mod_lt offset hm
    have hle : 2 ^ w - 1 ≤ 2 ^ w := Nat.sub_le _ _
    omega
  have hval : wordVal env (offsetMersWord w) = offset % (2 ^ w - 1) := by
    rw [offsetMersWord, wordVal_constWord, Nat.mod_eq_of_lt hlt]
  rw [hval, show modVal .mers w = 2 ^ w - 1 by rfl]
  exact nat_mod_cast_modEq offset (2 ^ w - 1)

private theorem offsetFermBias_cast {w : ℕ} :
    (offsetFermBias w : ℤ) = 1 - ((offset % (2 ^ w + 1) : ℕ) : ℤ) := rfl

def offsetFermConstWord (w : ℕ) : ℕ := (offset % (2 ^ w + 1)) - 2

theorem offsetFermConstWord_spec (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    offsetFermConstWord w < 2 ^ w ∧ 2 ≤ offset % (2 ^ w + 1) := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem offsetFermConstWord_mod (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    ((offsetFermConstWord w : ℕ) : ℤ) + 2 ≡ (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have h2 := (offsetFermConstWord_spec w hw).2
  unfold offsetFermConstWord
  have heq : (((offset % (2 ^ w + 1)) - 2 : ℕ) : ℤ) + 2 = ((offset % (2 ^ w + 1) : ℕ) : ℤ) := by omega
  rw [heq]
  have h := nat_mod_cast_modEq offset (2 ^ w + 1)
  simpa only [modVal] using h

def sumW : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + sumW ws

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

theorem sumW_pairWs : sumW pairWs = 184 := by decide
theorem sumW_fermWs : sumW fermWs = 132 := by decide

theorem evalPow2Rows_two_zero_cost :
    evalPow2RowsCost pow2W 2 0 = (⟨32, 32⟩ : Count) := by decide
theorem evalPow2Rows_two_zero_elab : evalPow2RowsElab pow2W 2 0 = 32 := by decide

theorem evalMersRows_two_zero_cost (w : ℕ) :
    evalMersRowsCost w 2 0 = (⟨w, w⟩ : Count) := by
  unfold evalMersRowsCost
  simp [biasPadRows]

theorem evalMersRows_two_zero_elab (w : ℕ) :
    evalMersRowsElab w 2 0 = w := by
  unfold evalMersRowsElab
  simp [biasPadRows]

theorem evalFermRows_offset_cost (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsCost w 2 (offsetFermBias w) = (⟨2 * w, 2 * w⟩ : Count) := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalFermRows_offset_elab (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    evalFermRowsElab w 2 (offsetFermBias w) = 2 * w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem evalPow2Rows_offset_sound (env : Environment K) (ap : Word pow2W) :
    soundJudge env (evalPow2Rows [ap, offsetPow2Word] 0)
      (fun out => (wordVal env out : ℤ) ≡
        (wordVal env ap : ℤ) + (offset : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  refine soundJudge.weaken (evalPow2Rows_sound env pow2W_pos [ap, offsetPow2Word] 0) ?_
  intro out h
  simp only [listWordSum, add_zero, sub_zero] at h
  have hc := offsetPow2Word_val env
  exact h.trans (Int.ModEq.add (Int.ModEq.refl _) hc)

theorem evalPow2Rows_offset_complete (env : ProverEnvironment K) (ap : Word pow2W) :
    completeJudge env (evalPow2Rows [ap, offsetPow2Word] 0)
      (fun out => (wordVal env.toEnvironment out : ℤ) ≡
        (wordVal env.toEnvironment ap : ℤ) + (offset : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  refine completeJudge.weaken (evalPow2Rows_complete env pow2W_pos [ap, offsetPow2Word] 0) ?_
  intro out h
  simp only [listWordSum, add_zero, sub_zero] at h
  have hc := offsetPow2Word_val env.toEnvironment
  exact h.trans (Int.ModEq.add (Int.ModEq.refl _) hc)

theorem evalMersRows_offset_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (am : Word w) :
    soundJudge env (evalMersRows [am, offsetMersWord w] 0)
      (fun out => (wordVal env out : ℤ) ≡
        (wordVal env am : ℤ) + (offset : ℤ) [ZMOD (modVal .mers w : ℤ)]) := by
  refine soundJudge.weaken (evalMersRows_sound env hw [am, offsetMersWord w] 0) ?_
  intro out h
  simp only [listWordSum, add_zero, sub_zero] at h
  have hc := offsetMersWord_val env hw
  exact h.trans (Int.ModEq.add (Int.ModEq.refl _) hc)

theorem evalMersRows_offset_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (am : Word w) :
    completeJudge env (evalMersRows [am, offsetMersWord w] 0)
      (fun out => (wordVal env.toEnvironment out : ℤ) ≡
        (wordVal env.toEnvironment am : ℤ) + (offset : ℤ) [ZMOD (modVal .mers w : ℤ)]) := by
  refine completeJudge.weaken (evalMersRows_complete env hw [am, offsetMersWord w] 0) ?_
  intro out h
  simp only [listWordSum, add_zero, sub_zero] at h
  have hc := offsetMersWord_val env.toEnvironment hw
  exact h.trans (Int.ModEq.add (Int.ModEq.refl _) hc)

theorem evalFermRows_offset_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) :
    soundJudge env (evalFermRows (fermPosRows af) (offsetFermBias w))
      (fun out => (wordVal env out : ℤ) ≡
        (wordVal env af : ℤ) + (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.weaken (evalFermRows_sound env hw (fermPosRows af) (offsetFermBias w)) ?_
  intro out h
  have hpos := listWordSum_fermPosRows env hw af
  have hmod := nat_mod_cast_modEq offset (2 ^ w + 1)
  have hbias : (offsetFermBias w : ℤ) = 1 - ((offset % (2 ^ w + 1) : ℕ) : ℤ) := rfl
  have hstep : (wordVal env out : ℤ) ≡
      ((wordVal env af : ℤ) + 1) - (offsetFermBias w) [ZMOD (modVal .ferm w : ℤ)] :=
    h.trans (Int.ModEq.sub_right (offsetFermBias w) hpos)
  have hsum : ((wordVal env af : ℤ) + 1) - (offsetFermBias w) =
      (wordVal env af : ℤ) + ((offset % (2 ^ w + 1) : ℕ) : ℤ) := by
    rw [hbias]; ring
  rw [hsum] at hstep
  have hmod' : ((offset % (2 ^ w + 1) : ℕ) : ℤ) ≡ (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    simpa only [show modVal .ferm w = 2 ^ w + 1 by rfl] using hmod
  exact hstep.trans (Int.ModEq.add (Int.ModEq.refl _) hmod')

theorem evalFermRows_offset_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) :
    completeJudge env (evalFermRows (fermPosRows af) (offsetFermBias w))
      (fun out => (wordVal env.toEnvironment out : ℤ) ≡
        (wordVal env.toEnvironment af : ℤ) + (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.weaken (evalFermRows_complete env hw (fermPosRows af) (offsetFermBias w)) ?_
  intro out h
  have hpos := listWordSum_fermPosRows env.toEnvironment hw af
  have hmod := nat_mod_cast_modEq offset (2 ^ w + 1)
  have hbias : (offsetFermBias w : ℤ) = 1 - ((offset % (2 ^ w + 1) : ℕ) : ℤ) := rfl
  have hstep : (wordVal env.toEnvironment out : ℤ) ≡
      ((wordVal env.toEnvironment af : ℤ) + 1) - (offsetFermBias w) [ZMOD (modVal .ferm w : ℤ)] :=
    h.trans (Int.ModEq.sub_right (offsetFermBias w) hpos)
  have hsum : ((wordVal env.toEnvironment af : ℤ) + 1) - (offsetFermBias w) =
      (wordVal env.toEnvironment af : ℤ) + ((offset % (2 ^ w + 1) : ℕ) : ℤ) := by
    rw [hbias]; ring
  rw [hsum] at hstep
  have hmod' : ((offset % (2 ^ w + 1) : ℕ) : ℤ) ≡ (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    simpa only [show modVal .ferm w = 2 ^ w + 1 by rfl] using hmod
  exact hstep.trans (Int.ModEq.add (Int.ModEq.refl _) hmod')

/-! Pair/Ferm vector constant-offset adders. -/

theorem evalFermConstOffset_offset_sound (env : Environment K) {w : ℕ} (hw1 : 1 ≤ w)
    (h2 : 2 ≤ offset % (2 ^ w + 1)) (af : Word (w + 1)) :
    soundJudge env (evalFermConstOffset w af (offsetFermConstWord w)) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env af : ℤ) + (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hlt : offsetFermConstWord w < 2 ^ w := by
    unfold offsetFermConstWord
    have hmodlt : offset % (2 ^ w + 1) < 2 ^ w + 1 := Nat.mod_lt _ (by positivity)
    omega
  refine soundJudge.weaken (evalFermConstOffset_sound env w hw1 af (offsetFermConstWord w) hlt) ?_
  intro out h
  have hmod : ((offsetFermConstWord w : ℕ) : ℤ) + 2 ≡ (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    unfold offsetFermConstWord
    have heq : (((offset % (2 ^ w + 1)) - 2 : ℕ) : ℤ) + 2 = ((offset % (2 ^ w + 1) : ℕ) : ℤ) := by omega
    rw [heq]
    have hm := nat_mod_cast_modEq offset (2 ^ w + 1)
    simpa only [modVal] using hm
  have h1 : ((wordVal env af : ℤ) + (offsetFermConstWord w : ℤ) + 2) ≡
      (wordVal env af : ℤ) + (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    have hh := (Int.ModEq.refl (wordVal env af : ℤ)).add hmod
    simpa only [Int.add_assoc] using hh
  exact h.trans h1

theorem evalFermConstOffset_offset_complete (env : ProverEnvironment K) {w : ℕ} (hw1 : 1 ≤ w)
    (h2 : 2 ≤ offset % (2 ^ w + 1)) (af : Word (w + 1)) :
    completeJudge env (evalFermConstOffset w af (offsetFermConstWord w)) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡
        (wordVal env.toEnvironment af : ℤ) + (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  have hlt : offsetFermConstWord w < 2 ^ w := by
    unfold offsetFermConstWord
    have hmodlt : offset % (2 ^ w + 1) < 2 ^ w + 1 := Nat.mod_lt _ (by positivity)
    omega
  refine completeJudge.weaken (evalFermConstOffset_complete env w hw1 af (offsetFermConstWord w) hlt) ?_
  intro out h
  let e := env.toEnvironment
  have hmod : ((offsetFermConstWord w : ℕ) : ℤ) + 2 ≡ (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    unfold offsetFermConstWord
    have heq : (((offset % (2 ^ w + 1)) - 2 : ℕ) : ℤ) + 2 = ((offset % (2 ^ w + 1) : ℕ) : ℤ) := by omega
    rw [heq]
    have hm := nat_mod_cast_modEq offset (2 ^ w + 1)
    simpa only [modVal] using hm
  have h1 : ((wordVal e af : ℤ) + (offsetFermConstWord w : ℤ) + 2) ≡
      (wordVal e af : ℤ) + (offset : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    have hh := (Int.ModEq.refl (wordVal e af : ℤ)).add hmod
    simpa only [Int.add_assoc] using hh
  exact h.trans h1

def pairAddOffset : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | w :: ws, hws, .cons am af ar => do
      let m ← evalMersRows [am, offsetMersWord w] 0
      let f ← evalFermConstOffset w af (offsetFermConstWord w)
      let rest ← pairAddOffset (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar
      pure (PairVec.cons m f rest)

def fermAddOffset : {ws : List ℕ} → AllPos ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil => pure .nil
  | w :: ws, hws, .cons af ar => do
      let f ← evalFermConstOffset w af (offsetFermConstWord w)
      let rest ← fermAddOffset (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar
      pure (FermVec.cons f rest)

def rnsAddOffset (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2ConstOffset a.p2
  let pairs ← pairAddOffset pairWs_pos a.pairs
  let ferms ← fermAddOffset fermWs_pos a.ferms
  return ⟨p2, pairs, ferms⟩

theorem pairAddOffset_cost : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a : PairVec ws),
    CostIs (pairAddOffset hws a) ⟨2 * sumW ws + ws.length, 2 * sumW ws + ws.length⟩
  | [], _, .nil => CostIs.pure _
  | w :: ws, hws, .cons am af ar => by
    unfold pairAddOffset
    refine costIs_eq (CostIs.bind (evalMersRows_cost [am, offsetMersWord w] 0) fun m =>
      CostIs.bind (evalFermConstOffset_cost w (hws w (List.mem_cons_self ..)) af (offsetFermConstWord w)) fun f =>
      CostIs.bind (pairAddOffset_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      CostIs.pure (PairVec.cons m f rest)) ?_
    simp only [List.length_cons, List.length_nil]
    rw [evalMersRows_two_zero_cost w]
    simp only [evalFermConstOffsetCost, sumW, List.length_cons, count_add_zero, count_add_mk]
    congr 1 <;> ring

theorem pairAddOffset_elab : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a : PairVec ws),
    ElabSpec (pairAddOffset hws a) (2 * sumW ws + ws.length)
  | [], _, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar => by
    unfold pairAddOffset
    refine (ElabSpec.bind (evalMersRows_elab [am, offsetMersWord w] 0) fun m =>
      ElabSpec.bind (evalFermConstOffset_elab w (hws w (List.mem_cons_self ..)) af (offsetFermConstWord w)) fun f =>
      ElabSpec.bind (pairAddOffset_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      ElabSpec.pure (PairVec.cons m f rest)).eq ?_
    simp only [List.length_cons, List.length_nil]
    rw [evalMersRows_two_zero_elab w]
    simp only [evalFermConstOffsetElab, sumW, List.length_cons]
    ring

theorem fermAddOffset_cost : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a : FermVec ws),
    CostIs (fermAddOffset hws a) ⟨sumW ws + ws.length, sumW ws + ws.length⟩
  | [], _, .nil => CostIs.pure _
  | w :: ws, hws, .cons af ar => by
    unfold fermAddOffset
    refine costIs_eq (CostIs.bind (evalFermConstOffset_cost w (hws w (List.mem_cons_self ..)) af (offsetFermConstWord w)) fun f =>
      CostIs.bind (fermAddOffset_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      CostIs.pure (FermVec.cons f rest)) ?_
    simp only [evalFermConstOffsetCost, sumW, List.length_cons, count_add_zero, count_add_mk]
    congr 1 <;> ring

theorem fermAddOffset_elab : ∀ {ws : List ℕ} (hws : AllPos ws)
    (a : FermVec ws),
    ElabSpec (fermAddOffset hws a) (sumW ws + ws.length)
  | [], _, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar => by
    unfold fermAddOffset
    refine (ElabSpec.bind (evalFermConstOffset_elab w (hws w (List.mem_cons_self ..)) af (offsetFermConstWord w)) fun f =>
      ElabSpec.bind (fermAddOffset_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar) fun rest =>
      ElabSpec.pure (FermVec.cons f rest)).eq ?_
    simp only [evalFermConstOffsetElab, sumW, List.length_cons]
    ring

theorem rnsAddOffset_cost (a : RnsVal) :
    CostIs (rnsAddOffset a) ⟨548, 548⟩ := by
  unfold rnsAddOffset
  refine costIs_eq (CostIs.bind (evalPow2ConstOffset_cost a.p2) fun p2 =>
    CostIs.bind (pairAddOffset_cost pairWs_pos a.pairs) fun pairs =>
    CostIs.bind (fermAddOffset_cost fermWs_pos a.ferms) fun ferms =>
    CostIs.pure (⟨p2, pairs, ferms⟩ : RnsVal)) ?_
  rw [sumW_pairWs, sumW_fermWs]
  decide

theorem rnsAddOffset_elab (a : RnsVal) : ElabSpec (rnsAddOffset a) 548 := by
  unfold rnsAddOffset
  refine (ElabSpec.bind (evalPow2ConstOffset_elab a.p2) fun p2 =>
    ElabSpec.bind (pairAddOffset_elab pairWs_pos a.pairs) fun pairs =>
    ElabSpec.bind (fermAddOffset_elab fermWs_pos a.ferms) fun ferms =>
    ElabSpec.pure (⟨p2, pairs, ferms⟩ : RnsVal)).eq ?_
  rw [sumW_pairWs, sumW_fermWs]
  decide

theorem pairAddOffset_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws)
      (hspec : ∀ w ∈ ws, 2 ≤ offset % (2 ^ w + 1)) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va →
      soundJudge env (pairAddOffset hws a) (fun out => PairRepresents env out (va + (offset : ℤ)))
  | [], _, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, hspec, .cons am af ar, va, ha => by
    unfold pairAddOffset
    refine soundJudge.bind (evalMersRows_offset_sound env (hws w (List.mem_cons_self ..)) am) fun m hm => ?_
    refine soundJudge.bind (evalFermConstOffset_offset_sound env (hws w (List.mem_cons_self ..))
      (hspec w (List.mem_cons_self ..)) af) fun f hf => ?_
    refine soundJudge.bind (pairAddOffset_sound env (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hspec u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply soundJudge.pure
    exact ⟨hm.trans (Int.ModEq.add ha.1 (Int.ModEq.refl _)), hf.trans (Int.ModEq.add ha.2.1 (Int.ModEq.refl _)), hr⟩

theorem pairAddOffset_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws)
      (hspec : ∀ w ∈ ws, 2 ≤ offset % (2 ^ w + 1)) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairAddOffset hws a) (fun out => PairRepresents env.toEnvironment out (va + (offset : ℤ)))
  | [], _, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, hspec, .cons am af ar, va, ha => by
    unfold pairAddOffset
    refine completeJudge.bind (evalMersRows_offset_complete env (hws w (List.mem_cons_self ..)) am) fun m hm => ?_
    refine completeJudge.bind (evalFermConstOffset_offset_complete env (hws w (List.mem_cons_self ..))
      (hspec w (List.mem_cons_self ..)) af) fun f hf => ?_
    refine completeJudge.bind (pairAddOffset_complete env (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hspec u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply completeJudge.pure
    exact ⟨hm.trans (Int.ModEq.add ha.1 (Int.ModEq.refl _)), hf.trans (Int.ModEq.add ha.2.1 (Int.ModEq.refl _)), hr⟩

theorem fermAddOffset_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws)
      (hspec : ∀ w ∈ ws, 2 ≤ offset % (2 ^ w + 1)) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va →
      soundJudge env (fermAddOffset hws a) (fun out => FermRepresents env out (va + (offset : ℤ)))
  | [], _, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, hspec, .cons af ar, va, ha => by
    unfold fermAddOffset
    refine soundJudge.bind (evalFermConstOffset_offset_sound env (hws w (List.mem_cons_self ..))
      (hspec w (List.mem_cons_self ..)) af) fun f hf => ?_
    refine soundJudge.bind (fermAddOffset_sound env (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hspec u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply soundJudge.pure
    exact ⟨hf.trans (Int.ModEq.add ha.1 (Int.ModEq.refl _)), hr⟩

theorem fermAddOffset_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws)
      (hspec : ∀ w ∈ ws, 2 ≤ offset % (2 ^ w + 1)) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermAddOffset hws a) (fun out => FermRepresents env.toEnvironment out (va + (offset : ℤ)))
  | [], _, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, hspec, .cons af ar, va, ha => by
    unfold fermAddOffset
    refine completeJudge.bind (evalFermConstOffset_offset_complete env (hws w (List.mem_cons_self ..))
      (hspec w (List.mem_cons_self ..)) af) fun f hf => ?_
    refine completeJudge.bind (fermAddOffset_complete env (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hspec u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply completeJudge.pure
    exact ⟨hf.trans (Int.ModEq.add ha.1 (Int.ModEq.refl _)), hr⟩

theorem rnsAddOffset_sound (env : Environment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsAddOffset a) (fun out => RnsRepresents env out (va + (offset : ℤ))) := by
  unfold rnsAddOffset
  refine soundJudge.bind (evalPow2ConstOffset_sound env a.p2) fun p2 hp2 => ?_
  refine soundJudge.bind (pairAddOffset_sound env pairWs_pos
    (fun w hw => (offsetFermConstWord_spec w (Or.inl hw)).2) ha.2.1) fun pairs hpairs => ?_
  refine soundJudge.bind (fermAddOffset_sound env fermWs_pos
    (fun w hw => (offsetFermConstWord_spec w (Or.inr hw)).2) ha.2.2) fun ferms hferms => ?_
  apply soundJudge.pure
  exact ⟨hp2.trans (Int.ModEq.add ha.1 (Int.ModEq.refl _)), hpairs, hferms⟩

theorem rnsAddOffset_complete (env : ProverEnvironment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsAddOffset a) (fun out => RnsRepresents env.toEnvironment out (va + (offset : ℤ))) := by
  unfold rnsAddOffset
  refine completeJudge.bind (evalPow2ConstOffset_complete env a.p2) fun p2 hp2 => ?_
  refine completeJudge.bind (pairAddOffset_complete env pairWs_pos
    (fun w hw => (offsetFermConstWord_spec w (Or.inl hw)).2) ha.2.1) fun pairs hpairs => ?_
  refine completeJudge.bind (fermAddOffset_complete env fermWs_pos
    (fun w hw => (offsetFermConstWord_spec w (Or.inr hw)).2) ha.2.2) fun ferms hferms => ?_
  apply completeJudge.pure
  exact ⟨hp2.trans (Int.ModEq.add ha.1 (Int.ModEq.refl _)), hpairs, hferms⟩

theorem pairAddOffset_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairAddOffset hws a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, ha => by
    unfold pairAddOffset
    refine Checked.bind (evalMersRows_checked [am, offsetMersWord w] 0 fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (ha h).1
      · exact affine_constWord _ _) fun m hm => ?_
    refine Checked.bind (evalFermConstOffset_checked w (hws w (List.mem_cons_self ..)) af
      (offsetFermConstWord w) (fun h => (ha h).2.1)) fun f hf => ?_
    refine Checked.bind (pairAddOffset_checked (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2.2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

theorem fermAddOffset_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermAddOffset hws a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, ha => by
    unfold fermAddOffset
    refine Checked.bind (evalFermConstOffset_checked w (hws w (List.mem_cons_self ..)) af
      (offsetFermConstWord w) (fun h => (ha h).1)) fun f hf => ?_
    refine Checked.bind (fermAddOffset_checked (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hf h, hr h⟩

theorem pairAddOffset_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairAddOffset hws a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, ha => by
    unfold pairAddOffset
    refine Safe.bind (evalMersRows_safe [am, offsetMersWord w] 0 fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact reads_constWord _ _ _) fun _ hm1 m hm => ?_
    refine Safe.bind (evalFermConstOffset_safe w (hws w (List.mem_cons_self ..)) af
      (offsetFermConstWord w) (ha.2.1.mono hm1)) fun _ hm2 f hf => ?_
    refine Safe.bind (pairAddOffset_safe (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest => ?_
    apply Safe.pure
    intro _ hm4
    exact ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
      fun i hi => (hf i hi).mono (le_trans hm3 hm4),
      pairReads_mono hm4 hrest⟩

theorem fermAddOffset_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermAddOffset hws a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, ha => by
    unfold fermAddOffset
    refine Safe.bind (evalFermConstOffset_safe w (hws w (List.mem_cons_self ..)) af
      (offsetFermConstWord w) ha.1) fun _ hm1 f hf => ?_
    refine Safe.bind (fermAddOffset_safe (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest => ?_
    apply Safe.pure
    intro _ hm3
    exact ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem rnsAddOffset_checked {aff : Prop} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsAddOffset a) RnsAffine := by
  unfold rnsAddOffset
  refine Checked.bind (evalPow2ConstOffset_checked a.p2 (fun h => (ha h).1)) fun p2 hp2 => ?_
  refine Checked.bind (pairAddOffset_checked pairWs_pos (fun h => (ha h).2.1)) fun pairs hpairs => ?_
  refine Checked.bind (fermAddOffset_checked fermWs_pos (fun h => (ha h).2.2)) fun ferms hferms => ?_
  exact Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsAddOffset_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsAddOffset a) (fun m v => RnsReads m v) := by
  unfold rnsAddOffset
  refine Safe.bind (evalPow2ConstOffset_safe a.p2 ha.1) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (pairAddOffset_safe pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs => ?_
  refine Safe.bind (fermAddOffset_safe fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms => ?_
  apply Safe.pure
  intro _ hm4
  exact ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
    pairReads_mono (le_trans hm3 hm4) hpairs, fermReads_mono hm4 hferms⟩

end GF2BatchTileTree

end

section

namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Specs.BabyJubJub (Point)
open Solution.BabyJubJubScalarMulGF2 GF2MontHelpers GF2Core GF2RnsVec GF2RnsOps GF2RnsMod GF2RnsExtra GF2MontRnsStep Short WeierCurve WeierRnsStep NineRow
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def oddSetupFastElab : ℕ := 4384

def oddSetupFast (g : OddGridOutput) : Circuit K (Vector (RnsVal × RnsVal) 8) := do
  let y10 ← rnsAddOffset g.a10.2.2.2.2
  let y30 ← rnsAddOffset g.a30.2.2.2.2
  let y11 ← rnsAddOffset g.a11.2.2.2.2
  let y31 ← rnsAddOffset g.a31.2.2.2.2
  let y12 ← rnsAddOffset g.a12.2.2.2.2
  let y32 ← rnsAddOffset g.a32.2.2.2.2
  let y13 ← rnsAddOffset g.a13.2.2.2.2
  let y33 ← rnsAddOffset g.a33.2.2.2.2
  pure #v[(g.a10.2.2.2.1, y10), (g.a30.2.2.2.1, y30), (g.a11.2.2.2.1, y11), (g.a31.2.2.2.1, y31),
    (g.a12.2.2.2.1, y12), (g.a32.2.2.2.1, y32), (g.a13.2.2.2.1, y13), (g.a33.2.2.2.1, y33)]

theorem oddSetupFast_cost (g : OddGridOutput) :
    CostIs (oddSetupFast g) ⟨4384, 4384⟩ := by
  unfold oddSetupFast
  exact costIs_eq
    (CostIs.bind (rnsAddOffset_cost _) fun y10 =>
     CostIs.bind (rnsAddOffset_cost _) fun y30 =>
     CostIs.bind (rnsAddOffset_cost _) fun y11 =>
     CostIs.bind (rnsAddOffset_cost _) fun y31 =>
     CostIs.bind (rnsAddOffset_cost _) fun y12 =>
     CostIs.bind (rnsAddOffset_cost _) fun y32 =>
     CostIs.bind (rnsAddOffset_cost _) fun y13 =>
     CostIs.bind (rnsAddOffset_cost _) fun y33 =>
     CostIs.pure _) (by decide)

theorem oddSetupFast_elab (g : OddGridOutput) :
    ElabSpec (oddSetupFast g) oddSetupFastElab := by
  unfold oddSetupFast oddSetupFastElab
  exact (ElabSpec.bind (rnsAddOffset_elab _) fun y10 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y30 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y11 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y31 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y12 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y32 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y13 =>
    ElabSpec.bind (rnsAddOffset_elab _) fun y33 =>
    ElabSpec.pure _).eq (by omega)

theorem oddSetupFast_sound (e : Environment K) (P Q Qorig : Point) (g : OddGridOutput)
    (hg : OddGridValid e P Q Qorig g) :
    soundJudge e (oddSetupFast g) (OddSetupFacts e g) := by
  have ⟨h10,h30,h11,h31,h12,h32,h13,h33,hp,hq⟩ := hg
  unfold oddSetupFast
  refine soundJudge.bind (rnsAddOffset_sound e g.a10.2.2.2.2 (wordVal e g.a10.2.1) h10.2.2.2.2) fun y10 hy10 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a30.2.2.2.2 (wordVal e g.a30.2.1) h30.2.2.2.2) fun y30 hy30 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a11.2.2.2.2 (wordVal e g.a11.2.1) h11.2.2.2.2) fun y11 hy11 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a31.2.2.2.2 (wordVal e g.a31.2.1) h31.2.2.2.2) fun y31 hy31 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a12.2.2.2.2 (wordVal e g.a12.2.1) h12.2.2.2.2) fun y12 hy12 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a32.2.2.2.2 (wordVal e g.a32.2.1) h32.2.2.2.2) fun y32 hy32 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a13.2.2.2.2 (wordVal e g.a13.2.1) h13.2.2.2.2) fun y13 hy13 => ?_
  refine soundJudge.bind (rnsAddOffset_sound e g.a33.2.2.2.2 (wordVal e g.a33.2.1) h33.2.2.2.2) fun y33 hy33 => ?_
  apply soundJudge.pure
  exact ⟨y10, y30, y11, y31, y12, y32, y13, y33, hy10, hy30, hy11, hy31, hy12, hy32, hy13, hy33, rfl⟩

theorem oddSetupFast_complete (e : ProverEnvironment K) (P Q Qorig : Point) (g : OddGridOutput)
    (hg : OddGridValid e.toEnvironment P Q Qorig g) :
    completeJudge e (oddSetupFast g) (OddSetupFacts e.toEnvironment g) := by
  have ⟨h10,h30,h11,h31,h12,h32,h13,h33,hp,hq⟩ := hg
  unfold oddSetupFast
  refine completeJudge.bind (rnsAddOffset_complete e g.a10.2.2.2.2 (wordVal e.toEnvironment g.a10.2.1) h10.2.2.2.2) fun y10 hy10 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a30.2.2.2.2 (wordVal e.toEnvironment g.a30.2.1) h30.2.2.2.2) fun y30 hy30 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a11.2.2.2.2 (wordVal e.toEnvironment g.a11.2.1) h11.2.2.2.2) fun y11 hy11 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a31.2.2.2.2 (wordVal e.toEnvironment g.a31.2.1) h31.2.2.2.2) fun y31 hy31 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a12.2.2.2.2 (wordVal e.toEnvironment g.a12.2.1) h12.2.2.2.2) fun y12 hy12 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a32.2.2.2.2 (wordVal e.toEnvironment g.a32.2.1) h32.2.2.2.2) fun y32 hy32 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a13.2.2.2.2 (wordVal e.toEnvironment g.a13.2.1) h13.2.2.2.2) fun y13 hy13 => ?_
  refine completeJudge.bind (rnsAddOffset_complete e g.a33.2.2.2.2 (wordVal e.toEnvironment g.a33.2.1) h33.2.2.2.2) fun y33 hy33 => ?_
  apply completeJudge.pure
  exact ⟨y10, y30, y11, y31, y12, y32, y13, y33, hy10, hy30, hy11, hy31, hy12, hy32, hy13, hy33, rfl⟩

theorem oddSetupFast_checked {aff : Prop} (g : OddGridOutput) (hg : aff → OddSetupAffine g) :
    Checked aff (oddSetupFast g) (OddGridProp RnsAffine) := by
  unfold oddSetupFast
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).1.2.2.2.2)) fun y10 hy10 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.1.2.2.2.2)) fun y30 hy30 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.2.1.2.2.2.2)) fun y11 hy11 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.2.2.1.2.2.2.2)) fun y31 hy31 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.2.2.2.1.2.2.2.2)) fun y12 hy12 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.2.2.2.2.1.2.2.2.2)) fun y32 hy32 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.2.2.2.2.2.1.2.2.2.2)) fun y13 hy13 => ?_
  refine Checked.bind (rnsAddOffset_checked (fun h => (hg h).2.2.2.2.2.2.2.2.2.2.2)) fun y33 hy33 => ?_
  apply Checked.pure
  intro h i
  rcases hg h with ⟨h10,h30,h11,h31,h12,h32,h13,h33⟩
  fin_cases i <;> simp_all [Vector.getElem_mk]
  all_goals first | exact h10.2.2.2.1 | exact h30.2.2.2.1 | exact h11.2.2.2.1 | exact h31.2.2.2.1 | exact h12.2.2.2.1 | exact h32.2.2.2.1 | exact h13.2.2.2.1 | exact h33.2.2.2.1

theorem oddSetupFast_safe {k : ℕ} (g : OddGridOutput) (hg : OddSetupReads k g) :
    Safe k (oddSetupFast g) (fun m T => OddGridProp (RnsReads m) T) := by
  rcases hg with ⟨h10,h30,h11,h31,h12,h32,h13,h33⟩
  unfold oddSetupFast
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h10 (by omega)).2.2.2.2)) fun m1 hm1 y10 hy10 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h30 (by omega)).2.2.2.2)) fun m2 hm2 y30 hy30 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h11 (by omega)).2.2.2.2)) fun m3 hm3 y11 hy11 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h31 (by omega)).2.2.2.2)) fun m4 hm4 y31 hy31 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h12 (by omega)).2.2.2.2)) fun m5 hm5 y12 hy12 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h32 (by omega)).2.2.2.2)) fun m6 hm6 y32 hy32 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h13 (by omega)).2.2.2.2)) fun m7 hm7 y13 hy13 => ?_
  refine Safe.bind (rnsAddOffset_safe ((readsMR_mono h33 (by omega)).2.2.2.2)) fun m8 hm8 y33 hy33 => ?_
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
