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
import Solution.BabyJubJubScalarMulGF2.TangentSelectiveAssert

namespace GF2BatchTileTree.HighWindow
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR Witgen
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2WitgenRns
open Solution.BabyJubJubScalarMulGF2.GF2Witgen
open Solution.BabyJubJubScalarMulGF2.WeierCurve
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulGF2.GF2RnsExtra
open Specs.BabyJubJub (q)
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

/-! ## Selective pair square omitting one Fermat slot -/

def pairFermSqrOrSkip (skip w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1)) : Circuit K (Word (w + 1)) :=
  if w = skip then pure af else
    signedSqrFermRows hw af >>= fun frows =>
    evalFermRows frows (signedSqrFermBias w) >>= fun f =>
    pure f

def pairFermSqrOrSkipCost (skip w : ℕ) : Count :=
  if w = skip then Count.zero else
    ⟨2, 2⟩ + evalFermRowsCost w (signedSqrFermRowCount w) (signedSqrFermBias w)

def pairFermSqrOrSkipElab (skip w : ℕ) : ℕ :=
  if w = skip then 0 else
    2 + evalFermRowsElab w (signedSqrFermRowCount w) (signedSqrFermBias w)

private theorem count_add_zero_p (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_zero_add_p (c : Count) : Count.zero + c = c := by
  cases c; change Count.mk (0 + _) (0 + _) = Count.mk _ _; simp
private theorem count_add_assoc_p (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]
private theorem readsW_mono_p {m m' n : ℕ} {w : Word n} (hw : ReadsW m w) (h : m ≤ m') :
    ReadsW m' w := fun i hi => (hw i hi).mono h

theorem pairFermSqrOrSkip_cost (skip w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1)) :
    CostIs (pairFermSqrOrSkip skip w hw af) (pairFermSqrOrSkipCost skip w) := by
  unfold pairFermSqrOrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact costIs_eq (CostIs.pure af) (by simp [pairFermSqrOrSkipCost, if_pos h])
  · rw [if_neg h]
    refine costIs_eq
      (costIs_bind_pred (signedSqrFermRows_cost hw af) (signedSqrFermRows_output_len hw af) fun frows hfl =>
       CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (signedSqrFermRowCount w) (signedSqrFermBias w))
         (evalFermRows_cost frows (signedSqrFermBias w)) (by simp [hfl])) fun f => CostIs.pure f)
      (by simp [pairFermSqrOrSkipCost, if_neg h, count_add_zero_p, count_add_assoc_p])

theorem pairFermSqrOrSkip_elab (skip w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1)) :
    ElabSpec (pairFermSqrOrSkip skip w hw af) (pairFermSqrOrSkipElab skip w) := by
  unfold pairFermSqrOrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact ElabSpec.eq (ElabSpec.pure af) (by simp [pairFermSqrOrSkipElab, if_pos h])
  · rw [if_neg h]
    refine ElabSpec.eq
      (elabSpec_bind_pred (signedSqrFermRows_elab hw af) (signedSqrFermRows_output_len hw af) fun frows hfl =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (signedSqrFermRowCount w) (signedSqrFermBias w))
         (evalFermRows_elab frows (signedSqrFermBias w)) (by simp [hfl])) fun f => ElabSpec.pure f)
      (by simp [pairFermSqrOrSkipElab, if_neg h, Nat.add_assoc])

theorem pairFermSqrOrSkip_checked {aff : Prop} (skip w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1))
    (haf : aff → Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW af) :
    Checked aff (pairFermSqrOrSkip skip w hw af) (fun f => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW f) := by
  unfold pairFermSqrOrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact Checked.pure af (p := fun f => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW f) fun h => haf h
  · rw [if_neg h]
    refine Checked.bind (signedSqrFermRows_checked hw af haf) fun frows hfrows => ?_
    refine Checked.bind (evalFermRows_checked frows (signedSqrFermBias w) fun h' x hx => (hfrows h').2 x hx) fun f hf => ?_
    exact Checked.pure f (p := fun f => Solution.BabyJubJubScalarMulGF2.GF2Core.AffineW f) hf

theorem pairFermSqrOrSkip_safe {n : ℕ} (skip w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1))
    (haf : ReadsW n af) :
    Safe n (pairFermSqrOrSkip skip w hw af) (fun m f => ReadsW m f) := by
  unfold pairFermSqrOrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact Safe.pure af (p := fun m f => ReadsW m f) (fun k hk => readsW_mono_p haf hk)
  · rw [if_neg h]
    refine Safe.bind (signedSqrFermRows_safe hw af haf) fun _ hm1 frows hfrows => ?_
    refine Safe.bind (evalFermRows_safe frows (signedSqrFermBias w) fun x hx => hfrows.2 x hx) fun _ hm2 f hf => ?_
    exact Safe.pure f (p := fun m f => ReadsW m f) fun _ hk => readsW_mono_p hf hk

theorem pairFermSqrOrSkip_sound (env : Environment K) (skip w : ℕ) (hw : 1 ≤ w) (af : Word (w + 1))
    (va : ℤ)
    (hin : w = skip ∨ (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (pairFermSqrOrSkip skip w hw af)
      (fun f => w = skip ∨ (wordVal env f : ℤ) ≡ va * va [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pairFermSqrOrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact soundJudge.pure af (Or.inl h)
  · rw [if_neg h]
    have hin' : (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] := hin.resolve_left h
    refine soundJudge.bind (signedSqrFermRows_sound env hw af) fun frows hfrows => ?_
    refine soundJudge.bind (evalFermRows_sound env hw frows (signedSqrFermBias w)) fun f hf => ?_
    refine soundJudge.pure f (Or.inr ?_)
    have hh := (hfrows.2.sub_right (signedSqrFermBias w)).trans (by
      simpa using (hin'.mul hin'))
    exact hf.trans hh

theorem pairFermSqrOrSkip_complete (env : ProverEnvironment K) (skip w : ℕ) (hw : 1 ≤ w)
    (af : Word (w + 1)) (va : ℤ)
    (hin : w = skip ∨ (wordVal env.toEnvironment af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)]) :
    completeJudge env (pairFermSqrOrSkip skip w hw af)
      (fun f => w = skip ∨ (wordVal env.toEnvironment f : ℤ) ≡ va * va [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pairFermSqrOrSkip
  by_cases h : w = skip
  · rw [if_pos h]
    exact completeJudge.pure af (Or.inl h)
  · rw [if_neg h]
    have hin' : (wordVal env.toEnvironment af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] := hin.resolve_left h
    refine completeJudge.bind (signedSqrFermRows_complete env hw af) fun frows hfrows => ?_
    refine completeJudge.bind (evalFermRows_complete env hw frows (signedSqrFermBias w)) fun f hf => ?_
    refine completeJudge.pure f (Or.inr ?_)
    have hh := (hfrows.2.sub_right (signedSqrFermBias w)).trans (by
      simpa using (hin'.mul hin'))
    exact hf.trans hh

def pairSqrSkip (skip : ℕ) : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | w :: ws, hws, .cons am af ar => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let mrows ← xorSqrMersRows hw am
    let m ← evalMersRows mrows 0
    let f ← pairFermSqrOrSkip skip w hw af
    let rest ← pairSqrSkip skip (fun u hu => hws u (List.mem_cons_of_mem w hu)) ar
    return .cons m f rest

def pairSqrSkipCost (skip : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws =>
    ⟨0, 0⟩ + evalMersRowsCost w (xorSqrMersRowCount w) 0 +
    pairFermSqrOrSkipCost skip w +
    pairSqrSkipCost skip ws

def pairSqrSkipElab (skip : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    0 + evalMersRowsElab w (xorSqrMersRowCount w) 0 +
    pairFermSqrOrSkipElab skip w +
    pairSqrSkipElab skip ws

theorem pairSqrSkip_cost :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (a : PairVec ws),
      CostIs (pairSqrSkip skip hws a) (pairSqrSkipCost skip ws)
  | [], skip, _, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, skip, hws, .cons am af ar => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq
      (costIs_bind_pred (xorSqrMersRows_cost hw am) (xorSqrMersRows_output_len hw am) fun mrows hml =>
       CostIs.bind (costIs_eq (c₂ := evalMersRowsCost w (xorSqrMersRowCount w) 0) (evalMersRows_cost mrows 0) (by simp [hml])) fun _ =>
       CostIs.bind (pairFermSqrOrSkip_cost skip w hw af) fun _ =>
       CostIs.bind (pairSqrSkip_cost skip _ ar) fun _ => CostIs.pure _)
      (by simp [pairSqrSkipCost, count_add_zero_p, count_add_assoc_p])

theorem pairSqrSkip_elab :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) (a : PairVec ws),
      ElabSpec (pairSqrSkip skip hws a) (pairSqrSkipElab skip ws)
  | [], skip, _, .nil => ElabSpec.pure _
  | w :: ws, skip, hws, .cons am af ar => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ElabSpec.eq
      (elabSpec_bind_pred (xorSqrMersRows_elab hw am) (xorSqrMersRows_output_len hw am) fun mrows hml =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalMersRowsElab w (xorSqrMersRowCount w) 0) (evalMersRows_elab mrows 0) (by simp [hml])) fun _ =>
       ElabSpec.bind (pairFermSqrOrSkip_elab skip w hw af) fun _ =>
       ElabSpec.bind (pairSqrSkip_elab skip _ ar) fun _ => ElabSpec.pure _)
      (by simp [pairSqrSkipElab, Nat.add_assoc])

theorem pairSqrSkip_checked {aff : Prop} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairSqrSkip skip hws a) PairAffine
  | [], skip, _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: ws, skip, hws, .cons am af ar, ha => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine Checked.bind (xorSqrMersRows_checked hw am (fun h => (ha h).1)) fun mrows hmrows => ?_
    refine Checked.bind (evalMersRows_checked mrows 0 fun h x hx => (hmrows h).2 x hx) fun _ hm => ?_
    refine Checked.bind (pairFermSqrOrSkip_checked skip w hw af (fun h => (ha h).2.1)) fun f hf => ?_
    refine Checked.bind (pairSqrSkip_checked skip _ (fun h => (ha h).2.2)) fun _ hrest => ?_
    exact Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairSqrSkip_safe {n : ℕ} :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairSqrSkip skip hws a) (fun m v => PairReads m v)
  | [], skip, _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, skip, hws, .cons am af ar, ha => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine Safe.bind (xorSqrMersRows_safe hw am ha.1) fun _ hm1 mrows hmrows => ?_
    refine Safe.bind (evalMersRows_safe mrows 0 fun x hx => hmrows.2 x hx) fun _ hm2 m hm => ?_
    refine Safe.bind (pairFermSqrOrSkip_safe skip w hw af (readsW_mono_p ha.2.1 (le_trans hm1 hm2))) fun _ hm3 f hf => ?_
    refine Safe.bind (pairSqrSkip_safe skip _ (pairReads_mono (le_trans hm1 (le_trans hm2 hm3)) ha.2.2)) fun _ hm4 rest hrest => ?_
    exact Safe.pure _ fun _ hm5 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm3 (le_trans hm4 hm5)),
       fun i hi => (hf i hi).mono (le_trans hm4 hm5),
       pairReads_mono hm5 hrest⟩

theorem pairSqrSkip_sound (env : Environment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresentsSkip skip env a va →
      soundJudge env (pairSqrSkip skip hws a) (fun r => PairRepresentsSkip skip env r (va * va))
  | [], skip, _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: ws, skip, hws, .cons am af ar, va, ha => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine soundJudge.bind (xorSqrMersRows_sound env hw am) fun mrows hmrows => ?_
    refine soundJudge.bind (evalMersRows_sound env hw mrows 0) fun m hm => ?_
    refine soundJudge.bind (pairFermSqrOrSkip_sound env skip w hw af va ha.2.1) fun f hf => ?_
    refine soundJudge.bind (pairSqrSkip_sound env skip _ ha.2.2) fun rest hrest => ?_
    exact soundJudge.pure _ ⟨hm.trans (by rw [sub_zero]; exact hmrows.2.trans (ha.1.mul ha.1)),
      hf, hrest⟩

theorem pairSqrSkip_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (skip : ℕ) (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresentsSkip skip env.toEnvironment a va →
      completeJudge env (pairSqrSkip skip hws a) (fun r => PairRepresentsSkip skip env.toEnvironment r (va * va))
  | [], skip, _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: ws, skip, hws, .cons am af ar, va, ha => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine completeJudge.bind (xorSqrMersRows_complete env hw am) fun mrows hmrows => ?_
    refine completeJudge.bind (evalMersRows_complete env hw mrows 0) fun m hm => ?_
    refine completeJudge.bind (pairFermSqrOrSkip_complete env skip w hw af va ha.2.1) fun f hf => ?_
    refine completeJudge.bind (pairSqrSkip_complete env skip _ ha.2.2) fun rest hrest => ?_
    exact completeJudge.pure _ ⟨hm.trans (by rw [sub_zero]; exact hmrows.2.trans (ha.1.mul ha.1)),
      hf, hrest⟩

/-! ## Selective rns square -/

def rnsSqrSkip (skip : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2rows ← xorSqrPow2Rows a.p2
  let p2 ← evalPow2Rows p2rows 0
  let pairs ← pairSqrSkip skip pairWs_pos a.pairs
  let ferms ← fermSqr fermWs_pos a.ferms
  return ⟨p2, pairs, ferms⟩

def rnsSqrSkipCost (skip : ℕ) : Count :=
  ⟨xorSqrPow2Cost pow2W, xorSqrPow2Cost pow2W⟩ +
  evalPow2RowsCost pow2W (xorSqrPow2RowCount pow2W) 0 +
  pairSqrSkipCost skip pairWs + fermSqrCost fermWs

def rnsSqrSkipElab (skip : ℕ) : ℕ :=
  xorSqrPow2Cost pow2W +
  evalPow2RowsElab pow2W (xorSqrPow2RowCount pow2W) 0 +
  pairSqrSkipElab skip pairWs + fermSqrElab fermWs

theorem rnsSqrSkip_cost (skip : ℕ) (a : RnsVal) : CostIs (rnsSqrSkip skip a) (rnsSqrSkipCost skip) :=
  costIs_eq
    (costIs_bind_pred (xorSqrPow2Rows_cost a.p2) (xorSqrPow2Rows_output_len a.p2) fun p2rows hpl =>
     CostIs.bind (costIs_eq (c₂ := evalPow2RowsCost pow2W (xorSqrPow2RowCount pow2W) 0) (evalPow2Rows_cost p2rows 0) (by simp [hpl])) fun _ =>
     CostIs.bind (pairSqrSkip_cost skip pairWs_pos a.pairs) fun _ =>
     CostIs.bind (fermSqr_cost fermWs_pos a.ferms) fun _ => CostIs.pure _)
    (by simp [rnsSqrSkipCost, count_add_zero_p, count_add_assoc_p])

theorem rnsSqrSkip_elab (skip : ℕ) (a : RnsVal) : ElabSpec (rnsSqrSkip skip a) (rnsSqrSkipElab skip) :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorSqrPow2Rows_elab a.p2) (xorSqrPow2Rows_output_len a.p2) fun p2rows hpl =>
     ElabSpec.bind (ElabSpec.eq (l₂ := evalPow2RowsElab pow2W (xorSqrPow2RowCount pow2W) 0) (evalPow2Rows_elab p2rows 0) (by simp [hpl])) fun _ =>
     ElabSpec.bind (pairSqrSkip_elab skip pairWs_pos a.pairs) fun _ =>
     ElabSpec.bind (fermSqr_elab fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsSqrSkipElab, Nat.add_assoc])

theorem rnsSqrSkip_checked {aff : Prop} {skip : ℕ} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsSqrSkip skip a) RnsAffine := by
  refine Checked.bind (xorSqrPow2Rows_checked a.p2 (fun h => (ha h).1)) fun p2rows hp2rows => ?_
  refine Checked.bind (evalPow2Rows_checked p2rows 0 fun h x hx => (hp2rows h).2 x hx) fun _ hp2 => ?_
  refine Checked.bind (pairSqrSkip_checked skip pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs => ?_
  refine Checked.bind (fermSqr_checked fermWs_pos (fun h => (ha h).2.2)) fun _ hferms => ?_
  exact Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsSqrSkip_safe {n : ℕ} {skip : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsSqrSkip skip a) (fun m v => RnsReads m v) :=
  Safe.bind (xorSqrPow2Rows_safe a.p2 ha.1) fun _ hm1 p2rows hp2rows =>
  Safe.bind (evalPow2Rows_safe p2rows 0 fun x hx => hp2rows.2 x hx) fun _ hm2 p2 hp2 =>
  Safe.bind (pairSqrSkip_safe skip pairWs_pos (pairReads_mono (le_trans hm1 hm2) ha.2.1)) fun _ hm3 pairs hpairs =>
  Safe.bind (fermSqr_safe fermWs_pos (fermReads_mono (le_trans hm1 (le_trans hm2 hm3)) ha.2.2)) fun _ hm4 ferms hferms =>
  Safe.pure _ fun _ hm5 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm3 (le_trans hm4 hm5)),
     pairReads_mono (le_trans hm4 hm5) hpairs,
     fermReads_mono hm5 hferms⟩

theorem rnsSqrSkip_sound (env : Environment K) {skip : ℕ} {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSqrSkip skip a) (fun r => RnsRepresentsSkip skip env r (va * va)) :=
  soundJudge.bind (xorSqrPow2Rows_sound env a.p2) fun p2rows hp2rows =>
  soundJudge.bind (evalPow2Rows_sound env pow2W_pos p2rows 0) fun p2 hp2 =>
  soundJudge.bind (pairSqrSkip_sound env skip pairWs_pos (pairRepresents_skip skip env ha.2.1)) fun pairs hpairs =>
  soundJudge.bind (fermSqr_sound env fermWs_pos ha.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨hp2.trans (by rw [sub_zero]; exact hp2rows.2.trans (ha.1.mul ha.1)), hpairs, hferms⟩

theorem rnsSqrSkip_complete (env : ProverEnvironment K) {skip : ℕ} {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSqrSkip skip a) (fun r => RnsRepresentsSkip skip env.toEnvironment r (va * va)) :=
  completeJudge.bind (xorSqrPow2Rows_complete env a.p2) fun p2rows hp2rows =>
  completeJudge.bind (evalPow2Rows_complete env pow2W_pos p2rows 0) fun p2 hp2 =>
  completeJudge.bind (pairSqrSkip_complete env skip pairWs_pos (pairRepresents_skip skip env.toEnvironment ha.2.1)) fun pairs hpairs =>
  completeJudge.bind (fermSqr_complete env fermWs_pos ha.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨hp2.trans (by rw [sub_zero]; exact hp2rows.2.trans (ha.1.mul ha.1)), hpairs, hferms⟩

end GF2BatchTileTree.HighWindow
