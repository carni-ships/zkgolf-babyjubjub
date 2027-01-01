import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FastConstSub
import Solution.BabyJubJubScalarMulGF2.FastSetupConst
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
namespace GF2BatchTileTree
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2 GF2Core GF2Arith GF2RnsVec GF2RnsOps GF2RnsExtra GF2RnsMod Solution.BabyJubJubScalarMulGF2.GF2RnsMul NineRow
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! Constant right/left subtraction on RNS vectors, replacing the generic
    `evalFermRows` (`2w`) by the constant-row Fermat CSA (`w + 1`) and the
    pow2 `evalPow2Rows` (`w`) by `addConstCin` (`w - 1`). -/

def subRightFermV (c w : ℕ) : ℕ :=
  ((-(c : ℤ) - 2) % ((2 ^ w + 1 : ℕ) : ℤ)).toNat

def subLeftFermV (c w : ℕ) : ℕ :=
  (((c : ℤ) + 1) % ((2 ^ w + 1 : ℕ) : ℤ)).toNat

def subRightPow2V (c : ℕ) : ℕ :=
  ((-(c : ℤ)) % ((2 ^ pow2W : ℕ) : ℤ)).toNat

def subLeftPow2V (c : ℕ) : ℕ :=
  (((c : ℤ) + 1) % ((2 ^ pow2W : ℕ) : ℤ)).toNat

private theorem opt_emod_toNat_lt (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (a % (m : ℤ)).toNat < m := by
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have h0 : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a (ne_of_gt hmz)
  have hlt : a % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos a hmz
  omega

private theorem opt_emod_toNat_cast (a : ℤ) {m : ℕ} (hm : 0 < m) :
    ((a % (m : ℤ)).toNat : ℤ) = a % (m : ℤ) := by
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  exact Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hmz))

private theorem opt_emod_modEq (a : ℤ) {m : ℕ} (hm : 0 < m) :
    (a % (m : ℤ)) ≡ a [ZMOD (m : ℤ)] := by
  rw [Int.ModEq, Int.emod_emod_of_dvd _ dvd_rfl]

private theorem opt_count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem opt_count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

theorem subRightFermV_modEq (c w : ℕ) :
    (subRightFermV c w : ℤ) ≡ -(c : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
  unfold subRightFermV
  have hm : 0 < 2 ^ w + 1 := Nat.succ_pos _
  have hmEq : (modVal .ferm w : ℤ) = ((2 ^ w + 1 : ℕ) : ℤ) := by simp [modVal]
  have hc := opt_emod_toNat_cast (-(c : ℤ) - 2) (m := 2 ^ w + 1) hm
  rw [hc, hmEq]
  exact opt_emod_modEq (-(c : ℤ) - 2) hm

theorem subLeftFermV_modEq (c w : ℕ) :
    (subLeftFermV c w : ℤ) ≡ (c : ℤ) + 1 [ZMOD (modVal .ferm w : ℤ)] := by
  unfold subLeftFermV
  have hm : 0 < 2 ^ w + 1 := Nat.succ_pos _
  have hmEq : (modVal .ferm w : ℤ) = ((2 ^ w + 1 : ℕ) : ℤ) := by simp [modVal]
  have hc := opt_emod_toNat_cast ((c : ℤ) + 1) (m := 2 ^ w + 1) hm
  rw [hc, hmEq]
  exact opt_emod_modEq ((c : ℤ) + 1) hm

theorem subRightPow2V_modEq (c : ℕ) :
    (subRightPow2V c : ℤ) ≡ -(c : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  unfold subRightPow2V
  have hm : 0 < 2 ^ pow2W := Nat.pow_pos (by decide)
  have hmEq : (modVal .pow2 pow2W : ℤ) = ((2 ^ pow2W : ℕ) : ℤ) := by simp [modVal]
  have hc := opt_emod_toNat_cast (-(c : ℤ)) (m := 2 ^ pow2W) hm
  rw [hc, hmEq]
  exact opt_emod_modEq (-(c : ℤ)) hm

theorem subLeftPow2V_modEq (c : ℕ) :
    (subLeftPow2V c : ℤ) ≡ (c : ℤ) + 1 [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  unfold subLeftPow2V
  have hm : 0 < 2 ^ pow2W := Nat.pow_pos (by decide)
  have hmEq : (modVal .pow2 pow2W : ℤ) = ((2 ^ pow2W : ℕ) : ℤ) := by simp [modVal]
  have hc := opt_emod_toNat_cast ((c : ℤ) + 1) (m := 2 ^ pow2W) hm
  rw [hc, hmEq]
  exact opt_emod_modEq ((c : ℤ) + 1) hm

theorem subRightPow2V_lt (c : ℕ) : subRightPow2V c < 2 ^ pow2W :=
  opt_emod_toNat_lt (-(c : ℤ)) (m := 2 ^ pow2W) (Nat.pow_pos (by decide))

theorem subLeftPow2V_lt (c : ℕ) : subLeftPow2V c < 2 ^ pow2W :=
  opt_emod_toNat_lt ((c : ℤ) + 1) (m := 2 ^ pow2W) (Nat.pow_pos (by decide))

theorem subRightFermV_offset_lt (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    subRightFermV offset w < 2 ^ w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem subRightFermV_tagU_lt (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    subRightFermV tagUVal w < 2 ^ w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem subLeftFermV_tagU_lt (w : ℕ) (hw : w ∈ pairWs ∨ w ∈ fermWs) :
    subLeftFermV tagUVal w < 2 ^ w := by
  rcases hw with h | h
  · simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Pow2 constant add -/

def evalPow2ConstAdd (v : ℕ) (a : Word pow2W) : Circuit K (Word pow2W) := do
  let (sum, _) ← addConstCin a v false
  pure sum

theorem evalPow2ConstAdd_cost (v : ℕ) (a : Word pow2W) :
    CostIs (evalPow2ConstAdd v a) ⟨pow2W - 1, pow2W - 1⟩ := by
  unfold evalPow2ConstAdd
  exact costIs_eq (CostIs.bind (addConstCin_cost a v false) fun r => CostIs.pure _) rfl

theorem evalPow2ConstAdd_elab (v : ℕ) (a : Word pow2W) :
    ElabSpec (evalPow2ConstAdd v a) (pow2W - 1) := by
  unfold evalPow2ConstAdd
  exact ElabSpec.eq (ElabSpec.bind (addConstCin_elab a v false) fun r => ElabSpec.pure _) rfl

theorem evalPow2ConstAdd_checked {aff : Prop} (v : ℕ) (a : Word pow2W)
    (ha : aff → GF2Core.AffineW a) :
    Checked aff (evalPow2ConstAdd v a) (fun out => GF2Core.AffineW out) := by
  unfold evalPow2ConstAdd
  exact Checked.bind (addConstCin_checked a v false ha) fun r hr => Checked.pure _ fun h => (hr h).1

theorem evalPow2ConstAdd_safe {k : ℕ} (v : ℕ) (a : Word pow2W) (ha : ReadsW k a) :
    Safe k (evalPow2ConstAdd v a) (fun m out => ReadsW m out) := by
  unfold evalPow2ConstAdd
  exact Safe.bind (addConstCin_safe a v false ha) fun _ _ r hr =>
    Safe.pure _ fun m hm => fun i hi => (hr.1 i hi).mono hm

theorem evalPow2ConstAdd_sound (env : Environment K) (v : ℕ) (a : Word pow2W) :
    soundJudge env (evalPow2ConstAdd v a) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env a : ℤ) + (wordVal env (constWord pow2W v) : ℤ)
        [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  unfold evalPow2ConstAdd
  refine soundJudge.bind (addConstCin_sound env a v false) fun r hr => ?_
  refine soundJudge.pure _ ?_
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr
  have h1 : (wordVal env r.1 : ℤ) ≡ (wordVal env a : ℤ) + (wordVal env (constWord pow2W v) : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .pow2 pow2W : ℤ) = (2 ^ pow2W : ℤ) by simp [modVal]]
    refine ⟨((r.2.eval env).val : ℤ), ?_⟩
    have hr' : (wordVal env a : ℤ) + (wordVal env (constWord pow2W v) : ℤ) =
        (wordVal env r.1 : ℤ) + (2 ^ pow2W : ℤ) * (r.2.eval env).val := by
      exact_mod_cast hr
    push_cast at hr' ⊢
    linarith
  exact h1

theorem evalPow2ConstAdd_complete (env : ProverEnvironment K) (v : ℕ) (a : Word pow2W) :
    completeJudge env (evalPow2ConstAdd v a) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ (wordVal env.toEnvironment a : ℤ) +
        (wordVal env.toEnvironment (constWord pow2W v) : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  unfold evalPow2ConstAdd
  refine completeJudge.bind (addConstCin_complete env a v false) fun r hr => ?_
  refine completeJudge.pure _ ?_
  let e := env.toEnvironment
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hr
  have h1 : (wordVal e r.1 : ℤ) ≡ (wordVal e a : ℤ) + (wordVal e (constWord pow2W v) : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    rw [Int.modEq_iff_dvd, show (modVal .pow2 pow2W : ℤ) = (2 ^ pow2W : ℤ) by simp [modVal]]
    refine ⟨((r.2.eval e).val : ℤ), ?_⟩
    have hr' : (wordVal e a : ℤ) + (wordVal e (constWord pow2W v) : ℤ) =
        (wordVal e r.1 : ℤ) + (2 ^ pow2W : ℤ) * (r.2.eval e).val := by
      exact_mod_cast hr
    push_cast at hr' ⊢
    linarith
  exact h1

/-! ### Right constant subtraction -/

def pairSubRightConstOpt : {ws : List ℕ} → AllPos ws → (c : ℕ) → PairVec ws → Circuit K (PairVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons am af ar => do
      let m ← evalMersRows [am] (c : ℤ)
      let f ← evalFermConstOffset w af (subRightFermV c w)
      let rest ← pairSubRightConstOpt (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar
      pure (PairVec.cons m f rest)

def fermSubRightConstOpt : {ws : List ℕ} → AllPos ws → (c : ℕ) → FermVec ws → Circuit K (FermVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons af ar => do
      let f ← evalFermConstOffset w af (subRightFermV c w)
      let rest ← fermSubRightConstOpt (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar
      pure (FermVec.cons f rest)

def rnsSubRightConstOpt (c : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2ConstAdd (subRightPow2V c) a.p2
  let pairs ← pairSubRightConstOpt pairWs_pos c a.pairs
  let ferms ← fermSubRightConstOpt fermWs_pos c a.ferms
  return ⟨p2, pairs, ferms⟩

theorem pairSubRightConstOpt_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : PairVec ws),
    CostIs (pairSubRightConstOpt hws c a)
      ⟨2 * constSumW ws + ws.length, 2 * constSumW ws + ws.length⟩
  | [], _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, .cons am af ar => by
    unfold pairSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalMersRows_cost [am] (c : ℤ)) fun m =>
      CostIs.bind (evalFermConstOffset_cost w hw1 af (subRightFermV c w)) fun f =>
      CostIs.bind (pairSubRightConstOpt_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar) fun rest =>
      CostIs.pure (PairVec.cons m f rest)) ?_
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
      evalMersRows_one_cost, evalFermConstOffsetCost, constSumW, opt_count_add_zero, opt_count_add_mk]
    congr 1 <;> ring

theorem pairSubRightConstOpt_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : PairVec ws),
    ElabSpec (pairSubRightConstOpt hws c a) (2 * constSumW ws + ws.length)
  | [], _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, .cons am af ar => by
    unfold pairSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalMersRows_elab [am] (c : ℤ)) fun m =>
      ElabSpec.bind (evalFermConstOffset_elab w hw1 af (subRightFermV c w)) fun f =>
      ElabSpec.bind (pairSubRightConstOpt_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar) fun rest =>
      ElabSpec.pure (PairVec.cons m f rest)).eq ?_
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
      evalMersRows_one_elab, evalFermConstOffsetElab, constSumW]
    ring

theorem fermSubRightConstOpt_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : FermVec ws),
    CostIs (fermSubRightConstOpt hws c a)
      ⟨constSumW ws + ws.length, constSumW ws + ws.length⟩
  | [], _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, .cons af ar => by
    unfold fermSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalFermConstOffset_cost w hw1 af (subRightFermV c w)) fun f =>
      CostIs.bind (fermSubRightConstOpt_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar) fun rest =>
      CostIs.pure (FermVec.cons f rest)) ?_
    simp only [evalFermConstOffsetCost, constSumW, List.length_cons, opt_count_add_zero, opt_count_add_mk]
    congr 1 <;> ring

theorem fermSubRightConstOpt_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : FermVec ws),
    ElabSpec (fermSubRightConstOpt hws c a) (constSumW ws + ws.length)
  | [], _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, .cons af ar => by
    unfold fermSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalFermConstOffset_elab w hw1 af (subRightFermV c w)) fun f =>
      ElabSpec.bind (fermSubRightConstOpt_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c ar) fun rest =>
      ElabSpec.pure (FermVec.cons f rest)).eq ?_
    simp only [evalFermConstOffsetElab, constSumW, List.length_cons]
    ring

theorem rnsSubRightConstOpt_cost (c : ℕ) (a : RnsVal) :
    CostIs (rnsSubRightConstOpt c a) ⟨548, 548⟩ := by
  unfold rnsSubRightConstOpt
  refine costIs_eq (CostIs.bind (evalPow2ConstAdd_cost (subRightPow2V c) a.p2) fun p2 =>
    CostIs.bind (pairSubRightConstOpt_cost pairWs_pos c a.pairs) fun pairs =>
    CostIs.bind (fermSubRightConstOpt_cost fermWs_pos c a.ferms) fun ferms =>
    CostIs.pure (⟨p2, pairs, ferms⟩ : RnsVal)) ?_
  decide

theorem rnsSubRightConstOpt_elab (c : ℕ) (a : RnsVal) :
    ElabSpec (rnsSubRightConstOpt c a) 548 := by
  unfold rnsSubRightConstOpt
  refine (ElabSpec.bind (evalPow2ConstAdd_elab (subRightPow2V c) a.p2) fun p2 =>
    ElabSpec.bind (pairSubRightConstOpt_elab pairWs_pos c a.pairs) fun pairs =>
    ElabSpec.bind (fermSubRightConstOpt_elab fermWs_pos c a.ferms) fun ferms =>
    ElabSpec.pure (⟨p2, pairs, ferms⟩ : RnsVal)).eq ?_
  decide

private theorem subRightFerm_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) (c : ℕ) (hv : subRightFermV c w < 2 ^ w) :
    soundJudge env (evalFermConstOffset w af (subRightFermV c w)) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env af : ℤ) - (c : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.weaken (evalFermConstOffset_sound env w hw af (subRightFermV c w) hv) ?_
  intro out h
  refine h.trans ?_
  have hv' := subRightFermV_modEq c w
  have hsum := (Int.ModEq.refl (wordVal env af : ℤ)).add (hv'.add_right 2)
  convert hsum using 1 <;> ring

private theorem subRightFerm_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) (c : ℕ) (hv : subRightFermV c w < 2 ^ w) :
    completeJudge env (evalFermConstOffset w af (subRightFermV c w)) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡
        (wordVal env.toEnvironment af : ℤ) - (c : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.weaken (evalFermConstOffset_complete env w hw af (subRightFermV c w) hv) ?_
  intro out h
  refine h.trans ?_
  have hv' := subRightFermV_modEq c w
  have hsum := (Int.ModEq.refl (wordVal env.toEnvironment af : ℤ)).add (hv'.add_right 2)
  convert hsum using 1 <;> ring

theorem pairSubRightConstOpt_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subRightFermV c w < 2 ^ w)
      {a : PairVec ws} {va : ℤ},
      PairRepresents env a va →
      soundJudge env (pairSubRightConstOpt hws c a) (fun out => PairRepresents env out (va - (c : ℤ)))
  | [], _, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons am af ar, va, ha => by
    unfold pairSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine soundJudge.bind (evalMersRows_sound env hw1 [am] (c : ℤ)) fun m hm => ?_
    refine soundJudge.bind (subRightFerm_sound env hw1 af c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine soundJudge.bind (pairSubRightConstOpt_sound env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply soundJudge.pure
    have hms : listWordSum env [am] = (wordVal env am : ℤ) := by simp only [listWordSum, add_zero]
    refine ⟨hm.trans (by rw [hms]; exact Int.ModEq.sub_right (c : ℤ) ha.1), hf.trans (Int.ModEq.sub_right (c : ℤ) ha.2.1), hr⟩

theorem pairSubRightConstOpt_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subRightFermV c w < 2 ^ w)
      {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairSubRightConstOpt hws c a)
        (fun out => PairRepresents env.toEnvironment out (va - (c : ℤ)))
  | [], _, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons am af ar, va, ha => by
    unfold pairSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine completeJudge.bind (evalMersRows_complete env hw1 [am] (c : ℤ)) fun m hm => ?_
    refine completeJudge.bind (subRightFerm_complete env hw1 af c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine completeJudge.bind (pairSubRightConstOpt_complete env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply completeJudge.pure
    have hms : listWordSum env.toEnvironment [am] = (wordVal env.toEnvironment am : ℤ) := by
      simp only [listWordSum, add_zero]
    refine ⟨hm.trans (by rw [hms]; exact Int.ModEq.sub_right (c : ℤ) ha.1), hf.trans (Int.ModEq.sub_right (c : ℤ) ha.2.1), hr⟩

theorem fermSubRightConstOpt_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subRightFermV c w < 2 ^ w)
      {a : FermVec ws} {va : ℤ},
      FermRepresents env a va →
      soundJudge env (fermSubRightConstOpt hws c a) (fun out => FermRepresents env out (va - (c : ℤ)))
  | [], _, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons af ar, va, ha => by
    unfold fermSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine soundJudge.bind (subRightFerm_sound env hw1 af c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine soundJudge.bind (fermSubRightConstOpt_sound env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply soundJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_right (c : ℤ) ha.1), hr⟩

theorem fermSubRightConstOpt_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subRightFermV c w < 2 ^ w)
      {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermSubRightConstOpt hws c a)
        (fun out => FermRepresents env.toEnvironment out (va - (c : ℤ)))
  | [], _, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons af ar, va, ha => by
    unfold fermSubRightConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine completeJudge.bind (subRightFerm_complete env hw1 af c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine completeJudge.bind (fermSubRightConstOpt_complete env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply completeJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_right (c : ℤ) ha.1), hr⟩

theorem rnsSubRightConstOpt_sound (env : Environment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va)
    (hltP : ∀ w ∈ pairWs, subRightFermV c w < 2 ^ w)
    (hltF : ∀ w ∈ fermWs, subRightFermV c w < 2 ^ w) :
    soundJudge env (rnsSubRightConstOpt c a) (fun out => RnsRepresents env out (va - (c : ℤ))) := by
  unfold rnsSubRightConstOpt
  refine soundJudge.bind (evalPow2ConstAdd_sound env (subRightPow2V c) a.p2) fun p2 hp2 => ?_
  have hpairs0 : soundJudge env (pairSubRightConstOpt pairWs_pos c a.pairs)
      (fun out => PairRepresents env out (va - (c : ℤ))) :=
    pairSubRightConstOpt_sound env c pairWs_pos hltP ha.2.1
  refine soundJudge.bind hpairs0 fun pairs hpairs => ?_
  have hferms0 : soundJudge env (fermSubRightConstOpt fermWs_pos c a.ferms)
      (fun out => FermRepresents env out (va - (c : ℤ))) :=
    fermSubRightConstOpt_sound env c fermWs_pos hltF ha.2.2
  refine soundJudge.bind hferms0 fun ferms hferms => ?_
  apply soundJudge.pure
  refine ⟨?_, hpairs, hferms⟩
  have hpv : (wordVal env (constWord pow2W (subRightPow2V c)) : ℤ) = (subRightPow2V c : ℤ) := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (subRightPow2V_lt c)]
  have hp' : (wordVal env p2 : ℤ) ≡ (wordVal env a.p2 : ℤ) + (subRightPow2V c : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h := hp2
    rw [hpv] at h
    exact h
  have hsum : (wordVal env a.p2 : ℤ) + (subRightPow2V c : ℤ) ≡
      (wordVal env a.p2 : ℤ) - (c : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have hv := subRightPow2V_modEq c
    have h := (Int.ModEq.refl (wordVal env a.p2 : ℤ)).add hv
    convert h using 1 <;> ring
  exact (hp'.trans hsum).trans (Int.ModEq.sub_right (c : ℤ) ha.1)

theorem rnsSubRightConstOpt_complete (env : ProverEnvironment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va)
    (hltP : ∀ w ∈ pairWs, subRightFermV c w < 2 ^ w)
    (hltF : ∀ w ∈ fermWs, subRightFermV c w < 2 ^ w) :
    completeJudge env (rnsSubRightConstOpt c a)
      (fun out => RnsRepresents env.toEnvironment out (va - (c : ℤ))) := by
  unfold rnsSubRightConstOpt
  refine completeJudge.bind (evalPow2ConstAdd_complete env (subRightPow2V c) a.p2) fun p2 hp2 => ?_
  have hpairs0 : completeJudge env (pairSubRightConstOpt pairWs_pos c a.pairs)
      (fun out => PairRepresents env.toEnvironment out (va - (c : ℤ))) :=
    pairSubRightConstOpt_complete env c pairWs_pos hltP ha.2.1
  refine completeJudge.bind hpairs0 fun pairs hpairs => ?_
  have hferms0 : completeJudge env (fermSubRightConstOpt fermWs_pos c a.ferms)
      (fun out => FermRepresents env.toEnvironment out (va - (c : ℤ))) :=
    fermSubRightConstOpt_complete env c fermWs_pos hltF ha.2.2
  refine completeJudge.bind hferms0 fun ferms hferms => ?_
  apply completeJudge.pure
  refine ⟨?_, hpairs, hferms⟩
  let e := env.toEnvironment
  have hpv : (wordVal e (constWord pow2W (subRightPow2V c)) : ℤ) = (subRightPow2V c : ℤ) := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (subRightPow2V_lt c)]
  have hp' : (wordVal e p2 : ℤ) ≡ (wordVal e a.p2 : ℤ) + (subRightPow2V c : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h := hp2
    rw [hpv] at h
    exact h
  have hsum : (wordVal e a.p2 : ℤ) + (subRightPow2V c : ℤ) ≡
      (wordVal e a.p2 : ℤ) - (c : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have hv := subRightPow2V_modEq c
    have h := (Int.ModEq.refl (wordVal e a.p2 : ℤ)).add hv
    convert h using 1 <;> ring
  exact (hp'.trans hsum).trans (Int.ModEq.sub_right (c : ℤ) ha.1)

theorem pairSubRightConstOpt_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairSubRightConstOpt hws c a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, ha => by
    unfold pairSubRightConstOpt
    refine Checked.bind (evalMersRows_checked [am] (c : ℤ) fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact (ha h).1) fun m hm => ?_
    refine Checked.bind (evalFermConstOffset_checked w (hws w (List.mem_cons_self ..)) af (subRightFermV c w)
      (fun h => (ha h).2.1)) fun f hf => ?_
    refine Checked.bind (pairSubRightConstOpt_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2.2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

theorem fermSubRightConstOpt_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermSubRightConstOpt hws c a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, ha => by
    unfold fermSubRightConstOpt
    refine Checked.bind (evalFermConstOffset_checked w (hws w (List.mem_cons_self ..)) af (subRightFermV c w)
      (fun h => (ha h).1)) fun f hf => ?_
    refine Checked.bind (fermSubRightConstOpt_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hf h, hr h⟩

theorem pairSubRightConstOpt_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairSubRightConstOpt hws c a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, ha => by
    unfold pairSubRightConstOpt
    refine Safe.bind (evalMersRows_safe [am] (c : ℤ) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact ha.1) fun _ hm1 m hm => ?_
    refine Safe.bind (evalFermConstOffset_safe w (hws w (List.mem_cons_self ..)) af (subRightFermV c w)
      (ha.2.1.mono hm1)) fun _ hm2 f hf => ?_
    refine Safe.bind (pairSubRightConstOpt_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest => ?_
    apply Safe.pure
    intro _ hm4
    exact ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
      fun i hi => (hf i hi).mono (le_trans hm3 hm4),
      pairReads_mono hm4 hrest⟩

theorem fermSubRightConstOpt_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermSubRightConstOpt hws c a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, ha => by
    unfold fermSubRightConstOpt
    refine Safe.bind (evalFermConstOffset_safe w (hws w (List.mem_cons_self ..)) af (subRightFermV c w)
      ha.1) fun _ hm1 f hf => ?_
    refine Safe.bind (fermSubRightConstOpt_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest => ?_
    apply Safe.pure
    intro _ hm3
    exact ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem rnsSubRightConstOpt_checked {aff : Prop} (c : ℕ) {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsSubRightConstOpt c a) RnsAffine := by
  unfold rnsSubRightConstOpt
  refine Checked.bind (evalPow2ConstAdd_checked (subRightPow2V c) a.p2 (fun h => (ha h).1)) fun p2 hp2 => ?_
  refine Checked.bind (pairSubRightConstOpt_checked c pairWs_pos (fun h => (ha h).2.1)) fun pairs hpairs => ?_
  refine Checked.bind (fermSubRightConstOpt_checked c fermWs_pos (fun h => (ha h).2.2)) fun ferms hferms => ?_
  exact Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsSubRightConstOpt_safe {n : ℕ} (c : ℕ) {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsSubRightConstOpt c a) (fun m v => RnsReads m v) := by
  unfold rnsSubRightConstOpt
  refine Safe.bind (evalPow2ConstAdd_safe (subRightPow2V c) a.p2 ha.1) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (pairSubRightConstOpt_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs => ?_
  refine Safe.bind (fermSubRightConstOpt_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms => ?_
  apply Safe.pure
  intro _ hm4
  exact ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
    pairReads_mono (le_trans hm3 hm4) hpairs, fermReads_mono hm4 hferms⟩

/-! ### Left constant subtraction -/

def pairSubLeftConstOpt : {ws : List ℕ} → AllPos ws → (c : ℕ) → PairVec ws → Circuit K (PairVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons bm bf br => do
      let m ← evalMersRows [notWord bm] (-(c : ℤ))
      let f ← evalFermConstOffset w (notWord bf) (subLeftFermV c w)
      let rest ← pairSubLeftConstOpt (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br
      pure (PairVec.cons m f rest)

def fermSubLeftConstOpt : {ws : List ℕ} → AllPos ws → (c : ℕ) → FermVec ws → Circuit K (FermVec ws)
  | [], _, _, .nil => pure .nil
  | w :: ws, hws, c, .cons bf br => do
      let f ← evalFermConstOffset w (notWord bf) (subLeftFermV c w)
      let rest ← fermSubLeftConstOpt (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br
      pure (FermVec.cons f rest)

def rnsSubLeftConstOpt (c : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2ConstAdd (subLeftPow2V c) (notWord a.p2)
  let pairs ← pairSubLeftConstOpt pairWs_pos c a.pairs
  let ferms ← fermSubLeftConstOpt fermWs_pos c a.ferms
  return ⟨p2, pairs, ferms⟩

theorem pairSubLeftConstOpt_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : PairVec ws),
    CostIs (pairSubLeftConstOpt hws c a)
      ⟨2 * constSumW ws + ws.length, 2 * constSumW ws + ws.length⟩
  | [], _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, .cons bm bf br => by
    unfold pairSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalMersRows_cost [notWord bm] (-(c : ℤ))) fun m =>
      CostIs.bind (evalFermConstOffset_cost w hw1 (notWord bf) (subLeftFermV c w)) fun f =>
      CostIs.bind (pairSubLeftConstOpt_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br) fun rest =>
      CostIs.pure (PairVec.cons m f rest)) ?_
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
      evalMersRows_one_cost, evalFermConstOffsetCost, constSumW, opt_count_add_zero, opt_count_add_mk]
    congr 1 <;> ring

theorem pairSubLeftConstOpt_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : PairVec ws),
    ElabSpec (pairSubLeftConstOpt hws c a) (2 * constSumW ws + ws.length)
  | [], _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, .cons bm bf br => by
    unfold pairSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalMersRows_elab [notWord bm] (-(c : ℤ))) fun m =>
      ElabSpec.bind (evalFermConstOffset_elab w hw1 (notWord bf) (subLeftFermV c w)) fun f =>
      ElabSpec.bind (pairSubLeftConstOpt_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br) fun rest =>
      ElabSpec.pure (PairVec.cons m f rest)).eq ?_
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
      evalMersRows_one_elab, evalFermConstOffsetElab, constSumW]
    ring

theorem fermSubLeftConstOpt_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : FermVec ws),
    CostIs (fermSubLeftConstOpt hws c a)
      ⟨constSumW ws + ws.length, constSumW ws + ws.length⟩
  | [], _, _, .nil => CostIs.pure _
  | w :: ws, hws, c, .cons bf br => by
    unfold fermSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq (CostIs.bind (evalFermConstOffset_cost w hw1 (notWord bf) (subLeftFermV c w)) fun f =>
      CostIs.bind (fermSubLeftConstOpt_cost (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br) fun rest =>
      CostIs.pure (FermVec.cons f rest)) ?_
    simp only [evalFermConstOffsetCost, constSumW, List.length_cons, opt_count_add_zero, opt_count_add_mk]
    congr 1 <;> ring

theorem fermSubLeftConstOpt_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (c : ℕ)
    (a : FermVec ws),
    ElabSpec (fermSubLeftConstOpt hws c a) (constSumW ws + ws.length)
  | [], _, _, .nil => ElabSpec.pure _
  | w :: ws, hws, c, .cons bf br => by
    unfold fermSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine (ElabSpec.bind (evalFermConstOffset_elab w hw1 (notWord bf) (subLeftFermV c w)) fun f =>
      ElabSpec.bind (fermSubLeftConstOpt_elab (fun u hu => hws u (List.mem_cons_of_mem w hu)) c br) fun rest =>
      ElabSpec.pure (FermVec.cons f rest)).eq ?_
    simp only [evalFermConstOffsetElab, constSumW, List.length_cons]
    ring

theorem rnsSubLeftConstOpt_cost (c : ℕ) (a : RnsVal) :
    CostIs (rnsSubLeftConstOpt c a) ⟨548, 548⟩ := by
  unfold rnsSubLeftConstOpt
  refine costIs_eq (CostIs.bind (evalPow2ConstAdd_cost (subLeftPow2V c) (notWord a.p2)) fun p2 =>
    CostIs.bind (pairSubLeftConstOpt_cost pairWs_pos c a.pairs) fun pairs =>
    CostIs.bind (fermSubLeftConstOpt_cost fermWs_pos c a.ferms) fun ferms =>
    CostIs.pure (⟨p2, pairs, ferms⟩ : RnsVal)) ?_
  decide

theorem rnsSubLeftConstOpt_elab (c : ℕ) (a : RnsVal) :
    ElabSpec (rnsSubLeftConstOpt c a) 548 := by
  unfold rnsSubLeftConstOpt
  refine (ElabSpec.bind (evalPow2ConstAdd_elab (subLeftPow2V c) (notWord a.p2)) fun p2 =>
    ElabSpec.bind (pairSubLeftConstOpt_elab pairWs_pos c a.pairs) fun pairs =>
    ElabSpec.bind (fermSubLeftConstOpt_elab fermWs_pos c a.ferms) fun ferms =>
    ElabSpec.pure (⟨p2, pairs, ferms⟩ : RnsVal)).eq ?_
  decide

private theorem ferm_notWord_add_modEq (env : Environment K) {w : ℕ} (bf : Word (w + 1))
    (c : ℕ) :
    (wordVal env (notWord bf) : ℤ) + (subLeftFermV c w : ℤ) + 2 ≡
      (c : ℤ) - (wordVal env bf : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have h2 : (2 ^ (w + 1) : ℤ) ≡ -2 [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-2, ?_⟩
    simp only [modVal]; push_cast; ring
  have hnw := wordVal_notWord env bf
  have hz : (wordVal env (notWord bf) : ℤ) + (wordVal env bf : ℤ) + 1 = (2 ^ (w + 1) : ℤ) := by
    exact_mod_cast hnw
  have hlin : (wordVal env (notWord bf) : ℤ) = (2 ^ (w + 1) : ℤ) - 1 - (wordVal env bf : ℤ) := by
    linarith
  rw [hlin]
  have hv := subLeftFermV_modEq c w
  have h := h2.add hv
  have h' := h.add (Int.ModEq.refl ((-1 - (wordVal env bf : ℤ)) + 2))
  convert h' using 1 <;> ring

private theorem subLeftFerm_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (bf : Word (w + 1)) (c : ℕ) (hv : subLeftFermV c w < 2 ^ w) :
    soundJudge env (evalFermConstOffset w (notWord bf) (subLeftFermV c w)) (fun out =>
      (wordVal env out : ℤ) ≡ (c : ℤ) - (wordVal env bf : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine soundJudge.weaken (evalFermConstOffset_sound env w hw (notWord bf) (subLeftFermV c w) hv) ?_
  intro out h
  exact h.trans (ferm_notWord_add_modEq env bf c)

private theorem subLeftFerm_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (bf : Word (w + 1)) (c : ℕ) (hv : subLeftFermV c w < 2 ^ w) :
    completeJudge env (evalFermConstOffset w (notWord bf) (subLeftFermV c w)) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡
        (c : ℤ) - (wordVal env.toEnvironment bf : ℤ) [ZMOD (modVal .ferm w : ℤ)]) := by
  refine completeJudge.weaken
    (evalFermConstOffset_complete env w hw (notWord bf) (subLeftFermV c w) hv) ?_
  intro out h
  exact h.trans (ferm_notWord_add_modEq env.toEnvironment bf c)

private theorem pow2_left_modEq (env : Environment K) (a : Word pow2W) (c : ℕ) :
    (wordVal env (notWord a) : ℤ) + (subLeftPow2V c : ℤ) ≡
      (c : ℤ) - (wordVal env a : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  have hnot := wordVal_notWord_pow2 env a
  have hv := subLeftPow2V_modEq c
  have h := hnot.add hv
  convert h using 1 <;> ring

theorem pairSubLeftConstOpt_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subLeftFermV c w < 2 ^ w)
      {a : PairVec ws} {va : ℤ},
      PairRepresents env a va →
      soundJudge env (pairSubLeftConstOpt hws c a) (fun out => PairRepresents env out ((c : ℤ) - va))
  | [], _, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons bm bf br, va, ha => by
    unfold pairSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine soundJudge.bind (evalMersRows_sound env hw1 [notWord bm] (-(c : ℤ))) fun m hm => ?_
    refine soundJudge.bind (subLeftFerm_sound env hw1 bf c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine soundJudge.bind (pairSubLeftConstOpt_sound env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply soundJudge.pure
    have hms : listWordSum env [notWord bm] = (wordVal env (notWord bm) : ℤ) := by
      simp only [listWordSum, add_zero]
    have hmer : (wordVal env (notWord bm) : ℤ) ≡ -(wordVal env bm : ℤ)
        [ZMOD (modVal .mers w : ℤ)] := wordVal_notWord_mers env bm
    have hm' : (wordVal env m : ℤ) ≡ (wordVal env (notWord bm) : ℤ) - (-(c : ℤ))
        [ZMOD (modVal .mers w : ℤ)] := by
      have h := hm
      rw [hms] at h
      exact h
    have h1 : (wordVal env m : ℤ) ≡ -(wordVal env bm : ℤ) - (-(c : ℤ))
        [ZMOD (modVal .mers w : ℤ)] :=
      hm'.trans (Int.ModEq.sub_right (-(c : ℤ)) hmer)
    have h1' : (wordVal env m : ℤ) ≡ (c : ℤ) - (wordVal env bm : ℤ)
        [ZMOD (modVal .mers w : ℤ)] := by
      convert h1 using 1 <;> ring
    exact ⟨h1'.trans (Int.ModEq.sub_left (c : ℤ) ha.1),
      hf.trans (Int.ModEq.sub_left (c : ℤ) ha.2.1), hr⟩

theorem pairSubLeftConstOpt_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subLeftFermV c w < 2 ^ w)
      {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairSubLeftConstOpt hws c a)
        (fun out => PairRepresents env.toEnvironment out ((c : ℤ) - va))
  | [], _, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons bm bf br, va, ha => by
    unfold pairSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine completeJudge.bind (evalMersRows_complete env hw1 [notWord bm] (-(c : ℤ))) fun m hm => ?_
    refine completeJudge.bind (subLeftFerm_complete env hw1 bf c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine completeJudge.bind (pairSubLeftConstOpt_complete env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2.2) fun rest hr => ?_
    apply completeJudge.pure
    have hms : listWordSum env.toEnvironment [notWord bm] =
        (wordVal env.toEnvironment (notWord bm) : ℤ) := by simp only [listWordSum, add_zero]
    have hmer : (wordVal env.toEnvironment (notWord bm) : ℤ) ≡
        -(wordVal env.toEnvironment bm : ℤ) [ZMOD (modVal .mers w : ℤ)] :=
      wordVal_notWord_mers env.toEnvironment bm
    have hm' : (wordVal env.toEnvironment m : ℤ) ≡
        (wordVal env.toEnvironment (notWord bm) : ℤ) - (-(c : ℤ))
        [ZMOD (modVal .mers w : ℤ)] := by
      have h := hm
      rw [hms] at h
      exact h
    have h1 : (wordVal env.toEnvironment m : ℤ) ≡
        -(wordVal env.toEnvironment bm : ℤ) - (-(c : ℤ)) [ZMOD (modVal .mers w : ℤ)] :=
      hm'.trans (Int.ModEq.sub_right (-(c : ℤ)) hmer)
    have h1' : (wordVal env.toEnvironment m : ℤ) ≡
        (c : ℤ) - (wordVal env.toEnvironment bm : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
      convert h1 using 1 <;> ring
    exact ⟨h1'.trans (Int.ModEq.sub_left (c : ℤ) ha.1),
      hf.trans (Int.ModEq.sub_left (c : ℤ) ha.2.1), hr⟩

theorem fermSubLeftConstOpt_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subLeftFermV c w < 2 ^ w)
      {a : FermVec ws} {va : ℤ},
      FermRepresents env a va →
      soundJudge env (fermSubLeftConstOpt hws c a) (fun out => FermRepresents env out ((c : ℤ) - va))
  | [], _, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons bf br, va, ha => by
    unfold fermSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine soundJudge.bind (subLeftFerm_sound env hw1 bf c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine soundJudge.bind (fermSubLeftConstOpt_sound env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply soundJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_left (c : ℤ) ha.1), hr⟩

theorem fermSubLeftConstOpt_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (hlt : ∀ w ∈ ws, subLeftFermV c w < 2 ^ w)
      {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermSubLeftConstOpt hws c a)
        (fun out => FermRepresents env.toEnvironment out ((c : ℤ) - va))
  | [], _, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, hlt, .cons bf br, va, ha => by
    unfold fermSubLeftConstOpt
    have hw1 : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine completeJudge.bind (subLeftFerm_complete env hw1 bf c (hlt w (List.mem_cons_self ..))) fun f hf => ?_
    refine completeJudge.bind (fermSubLeftConstOpt_complete env c
      (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun u hu => hlt u (List.mem_cons_of_mem w hu)) ha.2) fun rest hr => ?_
    apply completeJudge.pure
    exact ⟨hf.trans (Int.ModEq.sub_left (c : ℤ) ha.1), hr⟩

theorem rnsSubLeftConstOpt_sound (env : Environment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va)
    (hltP : ∀ w ∈ pairWs, subLeftFermV c w < 2 ^ w)
    (hltF : ∀ w ∈ fermWs, subLeftFermV c w < 2 ^ w) :
    soundJudge env (rnsSubLeftConstOpt c a) (fun out => RnsRepresents env out ((c : ℤ) - va)) := by
  unfold rnsSubLeftConstOpt
  refine soundJudge.bind (evalPow2ConstAdd_sound env (subLeftPow2V c) (notWord a.p2)) fun p2 hp2 => ?_
  have hpairs0 : soundJudge env (pairSubLeftConstOpt pairWs_pos c a.pairs)
      (fun out => PairRepresents env out ((c : ℤ) - va)) :=
    pairSubLeftConstOpt_sound env c pairWs_pos hltP ha.2.1
  refine soundJudge.bind hpairs0 fun pairs hpairs => ?_
  have hferms0 : soundJudge env (fermSubLeftConstOpt fermWs_pos c a.ferms)
      (fun out => FermRepresents env out ((c : ℤ) - va)) :=
    fermSubLeftConstOpt_sound env c fermWs_pos hltF ha.2.2
  refine soundJudge.bind hferms0 fun ferms hferms => ?_
  apply soundJudge.pure
  refine ⟨?_, hpairs, hferms⟩
  have hpv : (wordVal env (constWord pow2W (subLeftPow2V c)) : ℤ) = (subLeftPow2V c : ℤ) := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (subLeftPow2V_lt c)]
  have hp' : (wordVal env p2 : ℤ) ≡ (wordVal env (notWord a.p2) : ℤ) + (subLeftPow2V c : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h := hp2
    rw [hpv] at h
    exact h
  have hsum := pow2_left_modEq env a.p2 c
  exact (hp'.trans hsum).trans (Int.ModEq.sub_left (c : ℤ) ha.1)

theorem rnsSubLeftConstOpt_complete (env : ProverEnvironment K) (c : ℕ) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va)
    (hltP : ∀ w ∈ pairWs, subLeftFermV c w < 2 ^ w)
    (hltF : ∀ w ∈ fermWs, subLeftFermV c w < 2 ^ w) :
    completeJudge env (rnsSubLeftConstOpt c a)
      (fun out => RnsRepresents env.toEnvironment out ((c : ℤ) - va)) := by
  unfold rnsSubLeftConstOpt
  refine completeJudge.bind (evalPow2ConstAdd_complete env (subLeftPow2V c) (notWord a.p2)) fun p2 hp2 => ?_
  have hpairs0 : completeJudge env (pairSubLeftConstOpt pairWs_pos c a.pairs)
      (fun out => PairRepresents env.toEnvironment out ((c : ℤ) - va)) :=
    pairSubLeftConstOpt_complete env c pairWs_pos hltP ha.2.1
  refine completeJudge.bind hpairs0 fun pairs hpairs => ?_
  have hferms0 : completeJudge env (fermSubLeftConstOpt fermWs_pos c a.ferms)
      (fun out => FermRepresents env.toEnvironment out ((c : ℤ) - va)) :=
    fermSubLeftConstOpt_complete env c fermWs_pos hltF ha.2.2
  refine completeJudge.bind hferms0 fun ferms hferms => ?_
  apply completeJudge.pure
  refine ⟨?_, hpairs, hferms⟩
  let e := env.toEnvironment
  have hpv : (wordVal e (constWord pow2W (subLeftPow2V c)) : ℤ) = (subLeftPow2V c : ℤ) := by
    rw [wordVal_constWord, Nat.mod_eq_of_lt (subLeftPow2V_lt c)]
  have hp' : (wordVal e p2 : ℤ) ≡ (wordVal e (notWord a.p2) : ℤ) + (subLeftPow2V c : ℤ)
      [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h := hp2
    rw [hpv] at h
    exact h
  have hsum := pow2_left_modEq e a.p2 c
  exact (hp'.trans hsum).trans (Int.ModEq.sub_left (c : ℤ) ha.1)

theorem pairSubLeftConstOpt_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairSubLeftConstOpt hws c a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons bm bf br, ha => by
    unfold pairSubLeftConstOpt
    refine Checked.bind (evalMersRows_checked [notWord bm] (-(c : ℤ)) fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact affine_notWord (ha h).1) fun m hm => ?_
    refine Checked.bind (evalFermConstOffset_checked w (hws w (List.mem_cons_self ..))
      (notWord bf) (subLeftFermV c w) (fun h => affine_notWord (ha h).2.1)) fun f hf => ?_
    refine Checked.bind (pairSubLeftConstOpt_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2.2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

theorem fermSubLeftConstOpt_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermSubLeftConstOpt hws c a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons bf br, ha => by
    unfold fermSubLeftConstOpt
    refine Checked.bind (evalFermConstOffset_checked w (hws w (List.mem_cons_self ..))
      (notWord bf) (subLeftFermV c w) (fun h => affine_notWord (ha h).1)) fun f hf => ?_
    refine Checked.bind (fermSubLeftConstOpt_checked c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fun h => (ha h).2)) fun rest hr => ?_
    exact Checked.pure _ fun h => ⟨hf h, hr h⟩

theorem pairSubLeftConstOpt_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairSubLeftConstOpt hws c a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons bm bf br, ha => by
    unfold pairSubLeftConstOpt
    refine Safe.bind (evalMersRows_safe [notWord bm] (-(c : ℤ)) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl
      exact reads_notWord ha.1) fun _ hm1 m hm => ?_
    refine Safe.bind (evalFermConstOffset_safe w (hws w (List.mem_cons_self ..))
      (notWord bf) (subLeftFermV c w) (reads_notWord (ha.2.1.mono hm1))) fun _ hm2 f hf => ?_
    refine Safe.bind (pairSubLeftConstOpt_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest => ?_
    apply Safe.pure
    intro _ hm4
    exact ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
      fun i hi => (hf i hi).mono (le_trans hm3 hm4),
      pairReads_mono hm4 hrest⟩

theorem fermSubLeftConstOpt_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermSubLeftConstOpt hws c a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons bf br, ha => by
    unfold fermSubLeftConstOpt
    refine Safe.bind (evalFermConstOffset_safe w (hws w (List.mem_cons_self ..))
      (notWord bf) (subLeftFermV c w) (reads_notWord ha.1)) fun _ hm1 f hf => ?_
    refine Safe.bind (fermSubLeftConstOpt_safe c (fun u hu => hws u (List.mem_cons_of_mem w hu))
      (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest => ?_
    apply Safe.pure
    intro _ hm3
    exact ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem rnsSubLeftConstOpt_checked {aff : Prop} (c : ℕ) {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsSubLeftConstOpt c a) RnsAffine := by
  unfold rnsSubLeftConstOpt
  refine Checked.bind (evalPow2ConstAdd_checked (subLeftPow2V c) (notWord a.p2)
    (fun h => affine_notWord (ha h).1)) fun p2 hp2 => ?_
  refine Checked.bind (pairSubLeftConstOpt_checked c pairWs_pos (fun h => (ha h).2.1)) fun pairs hpairs => ?_
  refine Checked.bind (fermSubLeftConstOpt_checked c fermWs_pos (fun h => (ha h).2.2)) fun ferms hferms => ?_
  exact Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsSubLeftConstOpt_safe {n : ℕ} (c : ℕ) {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsSubLeftConstOpt c a) (fun m v => RnsReads m v) := by
  unfold rnsSubLeftConstOpt
  refine Safe.bind (evalPow2ConstAdd_safe (subLeftPow2V c) (notWord a.p2) (reads_notWord ha.1)) fun _ hm1 p2 hp2 => ?_
  refine Safe.bind (pairSubLeftConstOpt_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs => ?_
  refine Safe.bind (fermSubLeftConstOpt_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms => ?_
  apply Safe.pure
  intro _ hm4
  exact ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
    pairReads_mono (le_trans hm3 hm4) hpairs, fermReads_mono hm4 hferms⟩

/-! ### Instantiated interfaces for the live constants -/

theorem rnsSubRightConstOpt_offset_cost (a : RnsVal) :
    CostIs (rnsSubRightConstOpt offset a) ⟨548, 548⟩ :=
  rnsSubRightConstOpt_cost offset a

theorem rnsSubRightConstOpt_offset_elab (a : RnsVal) :
    ElabSpec (rnsSubRightConstOpt offset a) 548 :=
  rnsSubRightConstOpt_elab offset a

theorem rnsSubRightConstOpt_offset_sound (env : Environment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSubRightConstOpt offset a)
      (fun out => RnsRepresents env out (va - (offset : ℤ))) :=
  rnsSubRightConstOpt_sound env offset a va ha
    (fun w hw => subRightFermV_offset_lt w (Or.inl hw))
    (fun w hw => subRightFermV_offset_lt w (Or.inr hw))

theorem rnsSubRightConstOpt_offset_complete (env : ProverEnvironment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSubRightConstOpt offset a)
      (fun out => RnsRepresents env.toEnvironment out (va - (offset : ℤ))) :=
  rnsSubRightConstOpt_complete env offset a va ha
    (fun w hw => subRightFermV_offset_lt w (Or.inl hw))
    (fun w hw => subRightFermV_offset_lt w (Or.inr hw))

theorem rnsSubRightConstOpt_tagU_cost (a : RnsVal) :
    CostIs (rnsSubRightConstOpt tagUVal a) ⟨548, 548⟩ :=
  rnsSubRightConstOpt_cost tagUVal a

theorem rnsSubRightConstOpt_tagU_elab (a : RnsVal) :
    ElabSpec (rnsSubRightConstOpt tagUVal a) 548 :=
  rnsSubRightConstOpt_elab tagUVal a

theorem rnsSubRightConstOpt_tagU_sound (env : Environment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSubRightConstOpt tagUVal a)
      (fun out => RnsRepresents env out (va - (tagUVal : ℤ))) :=
  rnsSubRightConstOpt_sound env tagUVal a va ha
    (fun w hw => subRightFermV_tagU_lt w (Or.inl hw))
    (fun w hw => subRightFermV_tagU_lt w (Or.inr hw))

theorem rnsSubRightConstOpt_tagU_complete (env : ProverEnvironment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSubRightConstOpt tagUVal a)
      (fun out => RnsRepresents env.toEnvironment out (va - (tagUVal : ℤ))) :=
  rnsSubRightConstOpt_complete env tagUVal a va ha
    (fun w hw => subRightFermV_tagU_lt w (Or.inl hw))
    (fun w hw => subRightFermV_tagU_lt w (Or.inr hw))

theorem rnsSubLeftConstOpt_tagU_cost (a : RnsVal) :
    CostIs (rnsSubLeftConstOpt tagUVal a) ⟨548, 548⟩ :=
  rnsSubLeftConstOpt_cost tagUVal a

theorem rnsSubLeftConstOpt_tagU_elab (a : RnsVal) :
    ElabSpec (rnsSubLeftConstOpt tagUVal a) 548 :=
  rnsSubLeftConstOpt_elab tagUVal a

theorem rnsSubLeftConstOpt_tagU_sound (env : Environment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSubLeftConstOpt tagUVal a)
      (fun out => RnsRepresents env out ((tagUVal : ℤ) - va)) :=
  rnsSubLeftConstOpt_sound env tagUVal a va ha
    (fun w hw => subLeftFermV_tagU_lt w (Or.inl hw))
    (fun w hw => subLeftFermV_tagU_lt w (Or.inr hw))

theorem rnsSubLeftConstOpt_tagU_complete (env : ProverEnvironment K) (a : RnsVal) (va : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSubLeftConstOpt tagUVal a)
      (fun out => RnsRepresents env.toEnvironment out ((tagUVal : ℤ) - va)) :=
  rnsSubLeftConstOpt_complete env tagUVal a va ha
    (fun w hw => subLeftFermV_tagU_lt w (Or.inl hw))
    (fun w hw => subLeftFermV_tagU_lt w (Or.inr hw))

end GF2BatchTileTree
