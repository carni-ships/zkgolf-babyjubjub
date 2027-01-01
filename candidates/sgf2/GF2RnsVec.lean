import Solution.BabyJubJubScalarMulGF2.AffinePower
import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Solution.BabyJubJubScalarMulGF2.FermTree
import Solution.BabyJubJubScalarMulGF2.GF2RnsKara
import Solution.BabyJubJubScalarMulGF2.GF2RnsMul
import Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
import Solution.BabyJubJubScalarMulGF2.JointScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Solution.BabyJubJubScalarMulGF2.Prefix
import Solution.BabyJubJubScalarMulGF2.SharedMers
import Solution.BabyJubJubScalarMulGF2.Triple

/-!
# 27-Modulus Paired-Reduction LCM-RNS Vector Layer (`GF2RnsVec`)

Encapsulates our 519-bit LCM-RNS basis:
- 1 power-of-2 modulus: `2^48`
- 11 paired `(2^w - 1, 2^w + 1)` moduli: `w ∈ [10, 11, 12, 13, 14, 17, 19, 23, 27, 29, 31]`
  (each pair shares a single `2^(2w) - 1` Wallace tree during `toRns`)
- 4 single Fermat moduli `2^w + 1`: `w ∈ [16, 22, 24, 26]`

Provides:
- `rnsLimit_gt : 2 ^ 518 < rnsLcm` and `rnsCRT_unique`
- `RnsVal`, `RnsAffine`, `RnsReads`, `RnsRepresents`
- `toRns`, `rnsSub`, `rnsMulSub`
- `rnsAssertQuadLinZero` (unified zero-check for linear, `a * b + lin`, and `a^2 + lin` mod `rnsLcm`)
with full `cost`, `elab`, `checked`, `safe`, `sound`, and `complete` theorems.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsVec

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2ConstMulQ
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulGF2.GF2RnsNaf
open Solution.BabyJubJubScalarMulGF2.GF2RnsKara

set_option linter.unusedVariables false

/-! ## 0. Output-Length & Predicate-Bind Helpers -/

private theorem count_add_zero (c : Count) : c + Count.zero = c := by
  cases c; rfl

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c
  change Count.mk _ _ = Count.mk _ _
  simp [Nat.add_assoc]

private theorem count_zero_add (c : Count) : Count.zero + c = c := by
  cases c
  change Count.mk (0 + _) (0 + _) = Count.mk _ _
  simp

theorem costIs_bind_pred {α β : Type} {c : Circuit K (List α)} {f : List α → Circuit K β}
    {k₁ k₂ : Count} {len : ℕ}
    (hc : CostIs c k₁) (hlen : ∀ n, (c.output n).length = len)
    (hf : ∀ rs : List α, rs.length = len → CostIs (f rs) k₂) :
    CostIs (c >>= f) (k₁ + k₂) := by
  intro n
  rw [Circuit.bind_operations_eq, Challenge.CostR1CS.Lemmas.operationCount_append, hc n, hf _ (hlen n) _]

theorem elabSpec_bind_pred {α β : Type} {c : Circuit K (List α)} {f : List α → Circuit K β}
    {l₁ l₂ : ℕ} {len : ℕ}
    (hc : ElabSpec c l₁) (hlen : ∀ n, (c.output n).length = len)
    (hf : ∀ rs : List α, rs.length = len → ElabSpec (f rs) l₂) :
    ElabSpec (c >>= f) (l₁ + l₂) where
  length_eq n := by
    rw [Circuit.bind_localLength_eq, hc.length_eq n, (hf _ (hlen n)).length_eq _]
  plain n := by
    rw [Circuit.bind_operations_eq, plainOps_append]
    exact ⟨hc.plain n, (hf _ (hlen n)).plain _⟩

theorem mulPow2RowsAux_output_len {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w) (n : ℕ), ((mulPow2RowsAux a b k hk).output n).length = k
  | 0, _, _ => rfl
  | k + 1, hk, n => by
    simp only [mulPow2RowsAux, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
    exact congrArg (· + 1) (mulPow2RowsAux_output_len a b k (by omega) n)

theorem mulPow2Rows_output_len {w : ℕ} (a b : Word w) (n : ℕ) :
    ((mulPow2Rows a b).output n).length = mulPow2RowCount w := by
  unfold mulPow2Rows mulPow2RowCount
  split_ifs with h
  · rfl
  · exact mulPow2RowsAux_output_len a b w le_rfl n

theorem mulMersRowsAux_output_len {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w) (n : ℕ), ((mulMersRowsAux a b k hk).output n).length = k
  | 0, _, _ => rfl
  | k + 1, hk, n => by
    simp only [mulMersRowsAux, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
    exact congrArg (· + 1) (mulMersRowsAux_output_len a b k (by omega) n)

theorem mulMersRows_output_len {w : ℕ} (a b : Word w) (n : ℕ) :
    ((mulMersRows a b).output n).length = w :=
  mulMersRowsAux_output_len a b w le_rfl n

theorem mulFermLoAux_output_len {w : ℕ} (a b : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w) (n : ℕ), ((mulFermLoAux a b k hk).output n).length = k
  | 0, _, _ => rfl
  | k + 1, hk, n => by
    simp only [mulFermLoAux, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
    exact congrArg (· + 1) (mulFermLoAux_output_len a b k (by omega) n)

theorem mulFermRows_output_len {w : ℕ} (a b : Word (w + 1)) (n : ℕ) :
    ((mulFermRows a b).output n).length = w + 3 := by
  simp only [mulFermRows, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
  have h := mulFermLoAux_output_len (vpop a) (vpop b) w le_rfl n
  omega

theorem sqrPow2OffAux_output_len {w : ℕ} (a : Word w) :
    ∀ (k : ℕ) (hk : 2 * k ≤ w) (n : ℕ), ((sqrPow2OffAux a k hk).output n).length = k
  | 0, _, _ => rfl
  | k + 1, hk, n => by
    simp only [sqrPow2OffAux, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
    exact congrArg (· + 1) (sqrPow2OffAux_output_len a k (by omega) n)

theorem sqrPow2Rows_output_len {w : ℕ} (a : Word w) (n : ℕ) :
    ((sqrPow2Rows a).output n).length = sqrPow2RowCount w := by
  unfold sqrPow2Rows sqrPow2RowCount
  split_ifs with h
  · rfl
  · simp only [Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
    exact congrArg (· + 1) (sqrPow2OffAux_output_len a (w / 2) (by omega) n)

theorem sqrOffPackAux_output_len (ferm : Bool) {w : ℕ} (hw : 1 ≤ w) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w / 2) (n : ℕ), ((sqrOffPackAux ferm hw a k hk).output n).length = k
  | 0, _, _ => rfl
  | r + 1, hr, n => by
    simp only [sqrOffPackAux, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
    exact congrArg (· + 1) (sqrOffPackAux_output_len ferm hw a r (by omega) n)

theorem sqrMersRows_output_len {w : ℕ} (hw : 1 ≤ w) (a : Word w) (n : ℕ) :
    ((sqrMersRows hw a).output n).length = sqrMersRowCount w := by
  simp only [sqrMersRows, sqrMersRowCount, Circuit.bind_output_eq]
  split_ifs <;> simp [Circuit.pure_output_eq, sqrOffPackAux_output_len]

theorem sqrFermRows_output_len {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) (n : ℕ) :
    ((sqrFermRows hw a).output n).length = sqrFermRowCount w := by
  simp only [sqrFermRows, sqrFermRowCount, Circuit.bind_output_eq]
  split_ifs <;> simp [Circuit.pure_output_eq, sqrOffPackAux_output_len]

theorem sqrFermRowsNoBit0_output_len {w : ℕ} (hw : 1 ≤ w) (a : Word (w + 1)) (n : ℕ) :
    ((sqrFermRowsNoBit0 hw a).output n).length = sqrFermRowCountNoBit0 w := by
  simp only [sqrFermRowsNoBit0, sqrFermRowCountNoBit0, Circuit.bind_output_eq]
  split_ifs <;> simp [Circuit.pure_output_eq, sqrOffPackAux_output_len]

theorem cmulPow2RowsAux_len {w : ℕ} (c : ℕ) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), (cmulPow2RowsAux c a k hk).length = popcountBits c k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [cmulPow2RowsAux, popcountBits]
    split_ifs <;> simp [cmulPow2RowsAux_len c a k (by omega)]

theorem cmulPow2Rows_len {w : ℕ} (c : ℕ) (a : Word w) :
    (cmulPow2Rows c a).length = popcountBits c w :=
  cmulPow2RowsAux_len c a w le_rfl

theorem cmulMersRowsAux_len {w : ℕ} (c : ℕ) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), (cmulMersRowsAux c a k hk).length = popcountBits c k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [cmulMersRowsAux, popcountBits]
    split_ifs <;> simp [cmulMersRowsAux_len c a k (by omega)]

def cmulMersRowCount (w c : ℕ) : ℕ :=
  let m := 2 ^ w - 1
  let r := c % m
  let negR := m - r
  if popcountBits r w ≤ popcountBits negR w then popcountBits r w else popcountBits negR w

theorem cmulMersRows_len {w : ℕ} (c : ℕ) (a : Word w) :
    (cmulMersRows c a).length = cmulMersRowCount w c := by
  unfold cmulMersRows cmulMersRowCount; dsimp only []
  split_ifs <;> exact cmulMersRowsAux_len _ _ w le_rfl

theorem cmulFermLoAux_len {w : ℕ} (c : ℕ) (a : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w), (cmulFermLoAux c a k hk).length = popcountBits c k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [cmulFermLoAux, popcountBits]
    split_ifs <;> simp [cmulFermLoAux_len c a k (by omega)]

def cmulFermRowCount (w c : ℕ) : ℕ :=
  let m := 2 ^ w + 1
  let r := c % m
  if r = 0 then 0
  else if r = 2 ^ w then 2
  else
    let negR := m - r
    if r = 1 ∨ popcountBits r w ≤ popcountBits negR w then
      popcountBits r w + 1
    else
      popcountBits negR w + 1

theorem cmulFermRows_len {w : ℕ} (c : ℕ) (a : Word (w + 1)) :
    (cmulFermRows c a).length = cmulFermRowCount w c := by
  unfold cmulFermRows cmulFermRowCount; dsimp only []
  by_cases h0 : c % (2 ^ w + 1) = 0
  · simp [h0]
  · simp only [if_neg h0]
    by_cases h2w : c % (2 ^ w + 1) = 2 ^ w
    · simp [h2w]
    · simp only [if_neg h2w]
      split_ifs <;> simp [cmulFermLoAux_len]

/-! ## 1. Basis Definition, LCM Bound, and CRT Uniqueness -/

def pow2W : ℕ := 32
theorem pow2W_pos : 1 ≤ pow2W := by simp [pow2W]
abbrev pairWs : List ℕ := [7, 9, 11, 13, 19, 23, 17, 25, 29, 31]
abbrev fermWs : List ℕ := [14, 18, 22, 26, 16, 24, 12]

def pairModList : List ℕ → List ℕ
  | [] => []
  | w :: ws => (2 ^ w - 1) :: (2 ^ w + 1) :: pairModList ws

def fermModList : List ℕ → List ℕ
  | [] => []
  | w :: ws => (2 ^ w + 1) :: fermModList ws

def rnsModList : List ℕ :=
  2 ^ pow2W :: (pairModList pairWs ++ fermModList fermWs)

def listLcm : List ℕ → ℕ
  | [] => 1
  | m :: ms => Nat.lcm m (listLcm ms)

def rnsLcm : ℕ := listLcm rnsModList

/-- A multiple of L is zero if twice its absolute value is below 2L. -/
def rnsLimit : ℕ := 2 * rnsLcm

set_option exponentiation.threshold 600 in
theorem rnsLimit_gt : 13 * 2 ^ 508 < rnsLimit := by
  simp only [rnsLimit, rnsLcm, rnsModList, pairModList, fermModList, pow2W, pairWs, fermWs, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem listLcm_dvd_of_forall {l : List ℕ} {a : ℕ} (h : ∀ m ∈ l, m ∣ a) :
    listLcm l ∣ a := by
  induction l with
  | nil => exact one_dvd a
  | cons m ms ih =>
    simp only [listLcm]
    exact Nat.lcm_dvd (h m (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem m hx))

theorem rnsCRT_unique (x : ℤ) (habs : 2 * |x| < (rnsLimit : ℤ))
    (hmods : ∀ m ∈ rnsModList, (m : ℤ) ∣ x) : x = 0 := by
  have hdvd_nat : rnsLcm ∣ x.natAbs := by
    apply listLcm_dvd_of_forall
    intro m hm
    exact Int.ofNat_dvd_left.mp (hmods m hm)
  by_contra hne
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hne
  have hle : rnsLcm ≤ x.natAbs := Nat.le_of_dvd hpos hdvd_nat
  simp only [rnsLimit, Nat.cast_mul, Nat.cast_ofNat] at habs
  have hle_z : (rnsLcm : ℤ) ≤ |x| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  have hnonneg : 0 ≤ |x| := abs_nonneg x
  linarith

/-! ## 2. RNS Value Representation & Predicates -/

inductive PairVec : List ℕ → Type
  | nil : PairVec []
  | cons {w : ℕ} {ws : List ℕ} (m : Word w) (f : Word (w + 1)) (rest : PairVec ws) : PairVec (w :: ws)

inductive FermVec : List ℕ → Type
  | nil : FermVec []
  | cons {w : ℕ} {ws : List ℕ} (f : Word (w + 1)) (rest : FermVec ws) : FermVec (w :: ws)

structure RnsVal where
  p2 : Word pow2W
  pairs : PairVec pairWs
  ferms : FermVec fermWs

def PairAffine : {ws : List ℕ} → PairVec ws → Prop
  | [], .nil => True
  | _ :: _, .cons m f rest => GF2Core.AffineW m ∧ GF2Core.AffineW f ∧ PairAffine rest

def FermAffine : {ws : List ℕ} → FermVec ws → Prop
  | [], .nil => True
  | _ :: _, .cons f rest => GF2Core.AffineW f ∧ FermAffine rest

def RnsAffine (v : RnsVal) : Prop :=
  GF2Core.AffineW v.p2 ∧ PairAffine v.pairs ∧ FermAffine v.ferms

def PairReads (n : ℕ) : {ws : List ℕ} → PairVec ws → Prop
  | [], .nil => True
  | _ :: _, .cons m f rest => ReadsW n m ∧ ReadsW n f ∧ PairReads n rest

def FermReads (n : ℕ) : {ws : List ℕ} → FermVec ws → Prop
  | [], .nil => True
  | _ :: _, .cons f rest => ReadsW n f ∧ FermReads n rest

def RnsReads (n : ℕ) (v : RnsVal) : Prop :=
  ReadsW n v.p2 ∧ PairReads n v.pairs ∧ FermReads n v.ferms

theorem pairReads_mono {n m : ℕ} (h : n ≤ m) : ∀ {ws : List ℕ} {v : PairVec ws}, PairReads n v → PairReads m v
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _ _, h_all => let ⟨hm, hf, hr⟩ := h_all;
    ⟨fun i hi => (hm i hi).mono h, fun i hi => (hf i hi).mono h, pairReads_mono h hr⟩

theorem fermReads_mono {n m : ℕ} (h : n ≤ m) : ∀ {ws : List ℕ} {v : FermVec ws}, FermReads n v → FermReads m v
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h_all => let ⟨hf, hr⟩ := h_all;
    ⟨fun i hi => (hf i hi).mono h, fermReads_mono h hr⟩

theorem rnsReads_mono {n m : ℕ} (h : n ≤ m) {v : RnsVal} (hv : RnsReads n v) : RnsReads m v :=
  ⟨fun i hi => (hv.1 i hi).mono h, pairReads_mono h hv.2.1, fermReads_mono h hv.2.2⟩

def PairRepresents (env : Environment K) : {ws : List ℕ} → PairVec ws → ℤ → Prop
  | [], .nil, _ => True
  | w :: _, .cons m f rest, x =>
    (wordVal env m : ℤ) ≡ x [ZMOD (modVal .mers w : ℤ)] ∧
    (wordVal env f : ℤ) ≡ x [ZMOD (modVal .ferm w : ℤ)] ∧
    PairRepresents env rest x

def FermRepresents (env : Environment K) : {ws : List ℕ} → FermVec ws → ℤ → Prop
  | [], .nil, _ => True
  | w :: _, .cons f rest, x =>
    (wordVal env f : ℤ) ≡ x [ZMOD (modVal .ferm w : ℤ)] ∧
    FermRepresents env rest x

def RnsRepresents (env : Environment K) (v : RnsVal) (x : ℤ) : Prop :=
  (wordVal env v.p2 : ℤ) ≡ x [ZMOD (modVal .pow2 pow2W : ℤ)] ∧
  PairRepresents env v.pairs x ∧
  FermRepresents env v.ferms x

def AllPos (ws : List ℕ) : Prop := ∀ w ∈ ws, 1 ≤ w

theorem pairWs_pos : AllPos pairWs := by
  intro w hw; simp only [pairWs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem fermWs_pos : AllPos fermWs := by
  intro w hw; simp only [fermWs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## 3. Word → RNS Conversion (`toRns`) -/

def toPairVec {N : ℕ} (x : Word N) : (ws : List ℕ) → AllPos ws → Circuit K (PairVec ws)
  | [], _ => pure .nil
  | w :: ws, hws => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let (m, f) ← reducePair w x
    let rest ← toPairVec x ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    return .cons m f rest

def toPairVecCost (N : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws => reducePairCost N w + toPairVecCost N ws

def toPairVecElab (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => reducePairElab N w + toPairVecElab N ws

theorem toPairVec_cost {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), CostIs (toPairVec x ws hws) (toPairVecCost N ws)
  | [], _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws =>
    costIs_eq
      (CostIs.bind (reducePair_cost w x) fun _ =>
       CostIs.bind (toPairVec_cost x ws _) fun _ => CostIs.pure _)
      (by simp [toPairVecCost, count_add_zero])

theorem toPairVec_elab {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), ElabSpec (toPairVec x ws hws) (toPairVecElab N ws)
  | [], _ => ElabSpec.pure _
  | w :: ws, hws =>
    ElabSpec.eq
      (ElabSpec.bind (reducePair_elab w x) fun _ =>
       ElabSpec.bind (toPairVec_elab x ws _) fun _ => ElabSpec.pure _)
      (by simp [toPairVecElab])

theorem toPairVec_checked {aff : Prop} {N : ℕ} {x : Word N} (hx : aff → GF2Core.AffineW x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Checked aff (toPairVec x ws hws) PairAffine
  | [], _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws =>
    Checked.bind (reducePair_checked w x hx) fun _ hr =>
    Checked.bind (toPairVec_checked hx ws _) fun _ hrest =>
    Checked.pure _ fun h => ⟨(hr h).1, (hr h).2, hrest h⟩

theorem toPairVec_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Safe n (toPairVec x ws hws) (fun m v => PairReads m v)
  | [], _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws =>
    Safe.bind (reducePair_safe w x hx) fun _ hm1 r hr =>
    Safe.bind (toPairVec_safe (fun i hi => (hx i hi).mono hm1) ws _) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hr.1 i hi).mono (le_trans hm2 hm3),
       fun i hi => (hr.2 i hi).mono (le_trans hm2 hm3),
       pairReads_mono hm3 hrest⟩

theorem toPairVec_sound (env : Environment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      soundJudge env (toPairVec x ws hws) (fun v => PairRepresents env v (wordVal env x : ℤ))
  | [], _ => soundJudge.pure _ trivial
  | w :: ws, hws =>
    soundJudge.bind (reducePair_sound env w (hws w (List.mem_cons_self ..)) x) fun _ hr =>
    soundJudge.bind (toPairVec_sound env x ws _) fun _ hrest =>
    soundJudge.pure _ ⟨hr.1, hr.2, hrest⟩

theorem toPairVec_complete (env : ProverEnvironment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      completeJudge env (toPairVec x ws hws) (fun v => PairRepresents env.toEnvironment v (wordVal env.toEnvironment x : ℤ))
  | [], _ => completeJudge.pure _ trivial
  | w :: ws, hws =>
    completeJudge.bind (reducePair_complete env w (hws w (List.mem_cons_self ..)) x) fun _ hr =>
    completeJudge.bind (toPairVec_complete env x ws _) fun _ hrest =>
    completeJudge.pure _ ⟨hr.1, hr.2, hrest⟩

def toFermVec {N : ℕ} (x : Word N) : (ws : List ℕ) → AllPos ws → Circuit K (FermVec ws)
  | [], _ => pure .nil
  | w :: ws, hws => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let f ← reduceFerm w x
    let rest ← toFermVec x ws (fun u hu => hws u (List.mem_cons_of_mem w hu))
    return .cons f rest

def toFermVecCost (N : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws => reduceFermCost N w + toFermVecCost N ws

def toFermVecElab (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => reduceFermElab N w + toFermVecElab N ws

theorem toFermVec_cost {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), CostIs (toFermVec x ws hws) (toFermVecCost N ws)
  | [], _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws =>
    costIs_eq
      (CostIs.bind (reduceFerm_cost w x) fun _ =>
       CostIs.bind (toFermVec_cost x ws _) fun _ => CostIs.pure _)
      (by simp [toFermVecCost, count_add_zero])

theorem toFermVec_elab {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws), ElabSpec (toFermVec x ws hws) (toFermVecElab N ws)
  | [], _ => ElabSpec.pure _
  | w :: ws, hws =>
    ElabSpec.eq
      (ElabSpec.bind (reduceFerm_elab w x) fun _ =>
       ElabSpec.bind (toFermVec_elab x ws _) fun _ => ElabSpec.pure _)
      (by simp [toFermVecElab])

theorem toFermVec_checked {aff : Prop} {N : ℕ} {x : Word N} (hx : aff → GF2Core.AffineW x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Checked aff (toFermVec x ws hws) FermAffine
  | [], _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws =>
    Checked.bind (reduceFerm_checked w x hx) fun _ hr =>
    Checked.bind (toFermVec_checked hx ws _) fun _ hrest =>
    Checked.pure _ fun h => ⟨hr h, hrest h⟩

theorem toFermVec_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    ∀ (ws : List ℕ) (hws : AllPos ws), Safe n (toFermVec x ws hws) (fun m v => FermReads m v)
  | [], _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws =>
    Safe.bind (reduceFerm_safe w x hx) fun _ hm1 f hf =>
    Safe.bind (toFermVec_safe (fun i hi => (hx i hi).mono hm1) ws _) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem toFermVec_sound (env : Environment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      soundJudge env (toFermVec x ws hws) (fun v => FermRepresents env v (wordVal env x : ℤ))
  | [], _ => soundJudge.pure _ trivial
  | w :: ws, hws =>
    soundJudge.bind (reduceFerm_sound env w (hws w (List.mem_cons_self ..)) x) fun _ hf =>
    soundJudge.bind (toFermVec_sound env x ws _) fun _ hrest =>
    soundJudge.pure _ ⟨hf, hrest⟩

theorem toFermVec_complete (env : ProverEnvironment K) {N : ℕ} (x : Word N) :
    ∀ (ws : List ℕ) (hws : AllPos ws),
      completeJudge env (toFermVec x ws hws) (fun v => FermRepresents env.toEnvironment v (wordVal env.toEnvironment x : ℤ))
  | [], _ => completeJudge.pure _ trivial
  | w :: ws, hws =>
    completeJudge.bind (reduceFerm_complete env w (hws w (List.mem_cons_self ..)) x) fun _ hf =>
    completeJudge.bind (toFermVec_complete env x ws _) fun _ hrest =>
    completeJudge.pure _ ⟨hf, hrest⟩

/-! ### Two-stage shared-divisor `toRns` DAGs:
    - `reduceP11F22`: fold `x` once mod `2^44 - 1`, derive `pair(11)` and `ferm(22)` (−212 gates at `N=254`).
    - `reduceF16F24`: fold `x` once mod `2^96 - 1`, derive `ferm(16)` and `ferm(24)` (−96 gates at `N=254`). -/

private def pairWsTail : List ℕ := [17, 25, 29, 31]

private theorem pairWsTail_pos : AllPos pairWsTail := by
  intro w hw
  simp only [pairWsTail, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> omega

/-- Each paired channel and its double-width Fermat sibling share a first reduction. -/
def toRns {N : ℕ} (x : Word N) : Circuit K RnsVal := do
  let p2 := reducePow2 pow2W x
  let taps ← biasPrefix x
  let ((m7, f7), f14) ← Pad.triple 7 256 12549886 x
  let ((m9, f9), f18) ← Pad.triple 9 256 3219124216 x
  let ((m11, f11), f22) ← biasedTriple 11 (by decide) (atPeriod 220 x taps)
  let ((m13, f13), f26) ← biasedTriple 13 (by decide) (atPeriod 208 x taps)
  let (m19, f19) ← Pad.pair 19 246 524287 x
  let (m23, f23) ← Pad.pair 23 252 8388607 x
  let (f16, f24, f12) ← fermTree (atPeriod 192 x taps)
  let restPairs ← toPairVec x pairWsTail pairWsTail_pos
  return ⟨p2, .cons m7 f7 (.cons m9 f9 (.cons m11 f11 (.cons m13 f13 (.cons m19 f19 (.cons m23 f23 (restPairs)))))), .cons f14 (.cons f18 (.cons f22 (.cons f26 (.cons f16 (.cons f24 (.cons f12 (.nil)))))))⟩

def toRnsCost (N : ℕ) : Count :=
  prefixCost N + Pad.tripleCost 7 256 12549886 N + Pad.tripleCost 9 256 3219124216 N + biasedTripleCost 11 (tapLen N 220) + biasedTripleCost 13 (tapLen N 208) + Pad.pairCost 19 246 524287 N + Pad.pairCost 23 252 8388607 N + fermTreeCost (tapLen N 192) + toPairVecCost N pairWsTail

def toRnsElab (N : ℕ) : ℕ :=
  (N-252+60-1) + Pad.tripleElab 7 256 12549886 N + Pad.tripleElab 9 256 3219124216 N + biasedTripleElab 11 (tapLen N 220) + biasedTripleElab 13 (tapLen N 208) + Pad.pairElab 19 246 524287 N + Pad.pairElab 23 252 8388607 N + fermTreeElab (tapLen N 192) + toPairVecElab N pairWsTail

theorem toRns_cost {N : ℕ} (x : Word N) : CostIs (toRns x) (toRnsCost N) :=
  costIs_eq
    (CostIs.bind (biasPrefix_cost x) fun taps =>
     CostIs.bind (Pad.triple_cost 7 256 12549886 x) fun _ =>
     CostIs.bind (Pad.triple_cost 9 256 3219124216 x) fun _ =>
     CostIs.bind (biasedTriple_cost 11 (by decide) (atPeriod 220 x taps)) fun _ =>
     CostIs.bind (biasedTriple_cost 13 (by decide) (atPeriod 208 x taps)) fun _ =>
     CostIs.bind (Pad.pair_cost 19 246 524287 x) fun _ =>
     CostIs.bind (Pad.pair_cost 23 252 8388607 x) fun _ =>
     CostIs.bind (fermTree_cost (atPeriod 192 x taps)) fun _ =>
     CostIs.bind (toPairVec_cost x pairWsTail pairWsTail_pos) fun _ => CostIs.pure _)
    (by simp [toRnsCost, count_add_zero, count_add_assoc])

theorem toRns_elab {N : ℕ} (x : Word N) : ElabSpec (toRns x) (toRnsElab N) :=
  ElabSpec.eq
    (ElabSpec.bind (biasPrefix_elab x) fun taps =>
     ElabSpec.bind (Pad.triple_elab 7 256 12549886 x) fun _ =>
     ElabSpec.bind (Pad.triple_elab 9 256 3219124216 x) fun _ =>
     ElabSpec.bind (biasedTriple_elab 11 (by decide) (atPeriod 220 x taps)) fun _ =>
     ElabSpec.bind (biasedTriple_elab 13 (by decide) (atPeriod 208 x taps)) fun _ =>
     ElabSpec.bind (Pad.pair_elab 19 246 524287 x) fun _ =>
     ElabSpec.bind (Pad.pair_elab 23 252 8388607 x) fun _ =>
     ElabSpec.bind (fermTree_elab (atPeriod 192 x taps)) fun _ =>
     ElabSpec.bind (toPairVec_elab x pairWsTail pairWsTail_pos) fun _ => ElabSpec.pure _)
    (by simp [toRnsElab, add_assoc])

theorem toRns_checked {aff : Prop} {N : ℕ} {x : Word N} (hx : aff → GF2Core.AffineW x) :
    Checked aff (toRns x) RnsAffine :=
  Checked.bind (biasPrefix_checked hx) fun taps ht =>
  Checked.bind (Pad.triple_checked 7 256 12549886 hx) fun _ h1 =>
  Checked.bind (Pad.triple_checked 9 256 3219124216 hx) fun _ h2 =>
  Checked.bind (biasedTriple_checked 11 (by decide) (fun h => atPeriod_aff 220 (hx h) (ht h))) fun _ h3 =>
  Checked.bind (biasedTriple_checked 13 (by decide) (fun h => atPeriod_aff 208 (hx h) (ht h))) fun _ h4 =>
  Checked.bind (Pad.pair_checked 19 246 524287 hx) fun _ h5 =>
  Checked.bind (Pad.pair_checked 23 252 8388607 hx) fun _ h6 =>
  Checked.bind (fermTree_checked (fun h => atPeriod_aff 192 (hx h) (ht h))) fun _ h7 =>
  Checked.bind (toPairVec_checked hx pairWsTail pairWsTail_pos) fun _ hp =>
  Checked.pure _ fun h =>
    ⟨affine_sliceWord 0 pow2W (hx h),
     ⟨(h1 h).1,
      (h1 h).2.1,
      (h2 h).1,
      (h2 h).2.1,
      (h3 h).1,
      (h3 h).2.1,
      (h4 h).1,
      (h4 h).2.1,
      (h5 h).1,
      (h5 h).2,
      (h6 h).1,
      (h6 h).2,
      hp h⟩,
     ⟨(h1 h).2.2,
      (h2 h).2.2,
      (h3 h).2.2,
      (h4 h).2.2,
      (h7 h).1,
      (h7 h).2.1,
      (h7 h).2.2,
      trivial⟩⟩

theorem toRns_safe {n N : ℕ} {x : Word N} (hx : ReadsW n x) :
    Safe n (toRns x) (fun m v => RnsReads m v) :=
  Safe.bind (biasPrefix_safe hx) fun _ hm0 taps ht =>
  Safe.bind (Pad.triple_safe 7 256 12549886 (hx.mono (by omega))) fun _ hm1 _ h1 =>
  Safe.bind (Pad.triple_safe 9 256 3219124216 (hx.mono (by omega))) fun _ hm2 _ h2 =>
  Safe.bind (biasedTriple_safe 11 (by decide) ((atPeriod_read 220 (hx.mono hm0) ht).mono (le_trans hm1 hm2))) fun _ hm3 _ h3 =>
  Safe.bind (biasedTriple_safe 13 (by decide) ((atPeriod_read 208 (hx.mono hm0) ht).mono (le_trans hm1 (le_trans hm2 hm3)))) fun _ hm4 _ h4 =>
  Safe.bind (Pad.pair_safe 19 246 524287 (hx.mono (by omega))) fun _ hm5 _ h5 =>
  Safe.bind (Pad.pair_safe 23 252 8388607 (hx.mono (by omega))) fun _ hm6 _ h6 =>
  Safe.bind (fermTree_safe ((atPeriod_read 192 (hx.mono hm0) ht).mono (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))))))) fun _ hm7 _ h7 =>
  Safe.bind (toPairVec_safe (fun i hi => ((hx i hi).mono hm0).mono (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 hm7))))))) pairWsTail pairWsTail_pos) fun _ hm8 _ hp =>
  Safe.pure _ fun _ hm9 =>
    ⟨fun i hi => (reads_sliceWord 0 pow2W hx i hi).mono (le_trans hm0 (le_trans hm1 (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))))),
     ⟨fun i hi => (h1.1 i hi).mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))),
      fun i hi => (h1.2.1 i hi).mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))),
      fun i hi => (h2.1 i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))))),
      fun i hi => (h2.2.1 i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))))),
      fun i hi => (h3.1 i hi).mono (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))),
      fun i hi => (h3.2.1 i hi).mono (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))),
      fun i hi => (h4.1 i hi).mono (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))),
      fun i hi => (h4.2.1 i hi).mono (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))),
      fun i hi => (h5.1 i hi).mono (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))),
      fun i hi => (h5.2 i hi).mono (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))),
      fun i hi => (h6.1 i hi).mono (le_trans hm7 (le_trans hm8 hm9)),
      fun i hi => (h6.2 i hi).mono (le_trans hm7 (le_trans hm8 hm9)),
      pairReads_mono hm9 hp⟩,
     ⟨fun i hi => (h1.2.2 i hi).mono (le_trans hm2 (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))))),
      fun i hi => (h2.2.2 i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))))),
      fun i hi => (h3.2.2 i hi).mono (le_trans hm4 (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9))))),
      fun i hi => (h4.2.2 i hi).mono (le_trans hm5 (le_trans hm6 (le_trans hm7 (le_trans hm8 hm9)))),
      fun i hi => (h7.1 i hi).mono (le_trans hm8 hm9),
      fun i hi => (h7.2.1 i hi).mono (le_trans hm8 hm9),
      fun i hi => (h7.2.2 i hi).mono (le_trans hm8 hm9),
      trivial⟩⟩

theorem toRns_sound (env : Environment K) {N : ℕ} (hN : pow2W ≤ N) (x : Word N) :
    soundJudge env (toRns x) (fun v => RnsRepresents env v (wordVal env x : ℤ)) :=
  soundJudge.bind (biasPrefix_sound env x) fun taps ht =>
  soundJudge.bind (Pad.triple_sound env 7 256 12549886 x (by decide) (by decide) (by decide)) fun _ h1 =>
  soundJudge.bind (Pad.triple_sound env 9 256 3219124216 x (by decide) (by decide) (by decide)) fun _ h2 =>
  soundJudge.bind (biasedTriple_sound env 11 (by decide) (atPeriod 220 x taps) _ ((atPeriod_val env 220 (by decide) ht).of_dvd (by decide))) fun _ h3 =>
  soundJudge.bind (biasedTriple_sound env 13 (by decide) (atPeriod 208 x taps) _ ((atPeriod_val env 208 (by decide) ht).of_dvd (by decide))) fun _ h4 =>
  soundJudge.bind (Pad.pair_sound env 19 246 524287 x (by decide) (by decide)) fun _ h5 =>
  soundJudge.bind (Pad.pair_sound env 23 252 8388607 x (by decide) (by decide)) fun _ h6 =>
  soundJudge.bind (fermTree_sound env (atPeriod 192 x taps) _ ((atPeriod_val env 192 (by decide) ht).of_dvd (by decide))) fun _ h7 =>
  soundJudge.bind (toPairVec_sound env x pairWsTail pairWsTail_pos) fun _ hp =>
  soundJudge.pure _
    ⟨by rw [reducePow2, modVal]; push_cast; exact wordVal_sliceWord_zero env pow2W x hN,
     ⟨h1.1,
      h1.2.1,
      h2.1,
      h2.2.1,
      h3.1,
      h3.2.1,
      h4.1,
      h4.2.1,
      h5.1,
      h5.2,
      h6.1,
      h6.2,
      hp⟩,
     ⟨h1.2.2,
      h2.2.2,
      h3.2.2,
      h4.2.2,
      h7.1,
      h7.2.1,
      h7.2.2,
      trivial⟩⟩

theorem toRns_complete (env : ProverEnvironment K) {N : ℕ} (hN : pow2W ≤ N) (x : Word N) :
    completeJudge env (toRns x) (fun v => RnsRepresents env.toEnvironment v (wordVal env.toEnvironment x : ℤ)) :=
  completeJudge.bind (biasPrefix_complete env x) fun taps ht =>
  completeJudge.bind (Pad.triple_complete env 7 256 12549886 x (by decide) (by decide) (by decide)) fun _ h1 =>
  completeJudge.bind (Pad.triple_complete env 9 256 3219124216 x (by decide) (by decide) (by decide)) fun _ h2 =>
  completeJudge.bind (biasedTriple_complete env 11 (by decide) (atPeriod 220 x taps) _ ((atPeriod_val env.toEnvironment 220 (by decide) ht).of_dvd (by decide))) fun _ h3 =>
  completeJudge.bind (biasedTriple_complete env 13 (by decide) (atPeriod 208 x taps) _ ((atPeriod_val env.toEnvironment 208 (by decide) ht).of_dvd (by decide))) fun _ h4 =>
  completeJudge.bind (Pad.pair_complete env 19 246 524287 x (by decide) (by decide)) fun _ h5 =>
  completeJudge.bind (Pad.pair_complete env 23 252 8388607 x (by decide) (by decide)) fun _ h6 =>
  completeJudge.bind (fermTree_complete env (atPeriod 192 x taps) _ ((atPeriod_val env.toEnvironment 192 (by decide) ht).of_dvd (by decide))) fun _ h7 =>
  completeJudge.bind (toPairVec_complete env x pairWsTail pairWsTail_pos) fun _ hp =>
  completeJudge.pure _
    ⟨by rw [reducePow2, modVal]; push_cast; exact wordVal_sliceWord_zero env.toEnvironment pow2W x hN,
     ⟨h1.1,
      h1.2.1,
      h2.1,
      h2.2.1,
      h3.1,
      h3.2.1,
      h4.1,
      h4.2.1,
      h5.1,
      h5.2,
      h6.1,
      h6.2,
      hp⟩,
     ⟨h1.2.2,
      h2.2.2,
      h3.2.2,
      h4.2.2,
      h7.1,
      h7.2.1,
      h7.2.2,
      trivial⟩⟩

/-! ## 4. Single-Modulus Linear Row Helpers -/

def fermPosRows {w : ℕ} (x : Word (w + 1)) : List (Word w) :=
  [vpop x, bit0Word w ((1 : Wire) + x[w])]

def fermNegRows {w : ℕ} (x : Word (w + 1)) : List (Word w) :=
  [notWord (vpop x), bit0Word w x[w]]

theorem affine_fermPosRows {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    ∀ r ∈ fermPosRows x, GF2Core.AffineW r := by
  intro r hr
  simp only [fermPosRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · intro i hi; simpa [vpop] using hx i (by omega)
  · exact affine_bitScaleWord w (affine_add (affine_const 1) (hx w (by omega))) 1

theorem reads_fermPosRows {n w : ℕ} {x : Word (w + 1)} (hx : ReadsW n x) :
    ∀ r ∈ fermPosRows x, ReadsW n r := by
  intro r hr
  simp only [fermPosRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · intro i hi; simpa [vpop] using hx i (by omega)
  · exact reads_bitScaleWord w (Reads.add (Reads.const n 1) (hx w (by omega))) 1

theorem affine_fermNegRows {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    ∀ r ∈ fermNegRows x, GF2Core.AffineW r := by
  intro r hr
  simp only [fermNegRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact affine_notWord (fun i hi => by simpa [vpop] using hx i (by omega))
  · exact affine_bitScaleWord w (hx w (by omega)) 1

theorem reads_fermNegRows {n w : ℕ} {x : Word (w + 1)} (hx : ReadsW n x) :
    ∀ r ∈ fermNegRows x, ReadsW n r := by
  intro r hr
  simp only [fermNegRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact reads_notWord (fun i hi => by simpa [vpop] using hx i (by omega))
  · exact reads_bitScaleWord w (hx w (by omega)) 1

private theorem wordVal_vpop_eq (env : Environment K) {w : ℕ} (a : Word (w + 1)) :
    wordVal env (vpop a) = wordVal env a.pop := by
  simp only [wordVal_eq_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' : i < w := Finset.mem_range.mp hi
  simp only [vpop, Vector.getElem?_eq_getElem, hi', Option.getD_some, Vector.getElem_ofFn, Vector.getElem_pop]

theorem listWordSum_fermPosRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) :
    listWordSum env (fermPosRows x) ≡ (wordVal env x : ℤ) + 1 [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [fermPosRows, listWordSum, add_zero]
  rw [wordVal_bit0Word env hw]
  simp only [Expression.eval, f2_not_val]
  have hle : (x[w].eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
  rw [Nat.cast_sub hle, Nat.cast_one]
  have ha : (wordVal env x : ℤ) ≡ (wordVal env (vpop x) : ℤ) - ((x[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [wordVal_pop env x, ← wordVal_vpop_eq env x, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((x[w].eval env).val : ℤ), by push_cast; ring⟩
  have h1 := ha.symm.add_right 1
  convert h1 using 1; ring

theorem listWordSum_fermNegRows (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) :
    listWordSum env (fermNegRows x) ≡ -(wordVal env x : ℤ) - 2 [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [fermNegRows, listWordSum, add_zero]
  rw [wordVal_bit0Word env hw]
  have hn : (wordVal env (notWord (vpop x)) : ℤ) ≡ -(wordVal env (vpop x) : ℤ) - 2
      [ZMOD (modVal .ferm w : ℤ)] := by
    have hnw := wordVal_notWord env (vpop x)
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-1, by zify at hnw; linarith⟩
  have ha : (wordVal env x : ℤ) ≡ (wordVal env (vpop x) : ℤ) - ((x[w].eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [wordVal_pop env x, ← wordVal_vpop_eq env x, Int.modEq_iff_dvd,
        show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    exact ⟨-((x[w].eval env).val : ℤ), by push_cast; ring⟩
  have h1 := hn.add_right ((x[w].eval env).val : ℤ)
  have h2 := ha.symm.neg.add_right (-2)
  exact h1.trans (by convert h2 using 1 <;> ring)

theorem wordVal_notWord_pow2 (env : Environment K) {w : ℕ} (x : Word w) :
    (wordVal env (notWord x) : ℤ) ≡ -(wordVal env x : ℤ) - 1 [ZMOD (modVal .pow2 w : ℤ)] := by
  have hn := wordVal_notWord env x
  rw [Int.modEq_iff_dvd, show (modVal .pow2 w : ℤ) = (2 ^ w : ℤ) by simp [modVal]]
  exact ⟨-1, by zify at hn; linarith⟩

theorem wordVal_notWord_mers (env : Environment K) {w : ℕ} (x : Word w) :
    (wordVal env (notWord x) : ℤ) ≡ -(wordVal env x : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hn := wordVal_notWord env x
  have h1le : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
  rw [Int.modEq_iff_dvd, show (modVal .mers w : ℤ) = (2 ^ w - 1 : ℤ) by simp [modVal, h1le]]
  exact ⟨-1, by zify [h1le] at hn ⊢; linarith⟩

/-- Negative constant modulo `modVal k w` for `-q * k` rows. -/
def negModConst (k : ModKind) (w q : ℕ) : ℕ :=
  let m := modVal k w
  (m - q % m) % m

theorem negModConst_mod (k : ModKind) {w : ℕ} (hw : 1 ≤ w) (q : ℕ) :
    (negModConst k w q : ℤ) ≡ -(q : ℤ) [ZMOD (modVal k w : ℤ)] := by
  unfold negModConst; dsimp only []
  have hm_pos : 0 < modVal k w := modVal_pos k hw
  have hle : q % modVal k w ≤ modVal k w := Nat.le_of_lt (Nat.mod_lt q hm_pos)
  have h1 : (((modVal k w - q % modVal k w) % modVal k w : ℕ) : ℤ) ≡
      ((modVal k w - q % modVal k w : ℕ) : ℤ) [ZMOD (modVal k w : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast Nat.mod_mod _ _
  have h2 : ((modVal k w - q % modVal k w : ℕ) : ℤ) ≡ -((q % modVal k w : ℕ) : ℤ)
      [ZMOD (modVal k w : ℤ)] := by
    rw [Int.modEq_iff_dvd, Nat.cast_sub hle]
    exact ⟨-1, by ring⟩
  have h3 : ((q % modVal k w : ℕ) : ℤ) ≡ (q : ℤ) [ZMOD (modVal k w : ℤ)] := by
    rw [Int.ModEq]; exact_mod_cast Nat.mod_mod q (modVal k w)
  exact h1.trans (h2.trans h3.neg)

/-! ## 5. RNS Subtraction (`rnsSub a b` computes `a - b`) -/

private theorem affine_vpop {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) : GF2Core.AffineW (vpop x) :=
  fun i hi => by simpa [vpop, Vector.getElem_ofFn, Vector.getElem_pop] using hx i (by omega)

private theorem reads_vpop {n w : ℕ} {x : Word (w + 1)} (hx : ReadsW n x) : ReadsW n (vpop x) :=
  fun i hi => by simpa [vpop, Vector.getElem_ofFn, Vector.getElem_pop] using hx i (by omega)


/-! ### Fast `2w+2`-gate Fermat Subtraction (`fermSubOpt`) -/

private theorem reads_add' {n : ℕ} {a b : Wire} (ha : Reads n a) (hb : Reads n b) :
    Reads n (a + b) := fun env env' he => by
  change (a.eval env.toEnvironment) + (b.eval env.toEnvironment) =
         (a.eval env'.toEnvironment) + (b.eval env'.toEnvironment)
  have ha' := ha env env' he; dsimp only at ha'
  have hb' := hb env env' he; dsimp only at hb'
  rw [ha', hb']

def addIncFrom (cin : Wire) : {k : ℕ} → Word k → Circuit K (Word k × Wire)
  | 0, _ => pure (#v[], cin)
  | k + 1, a => do
    let c ← andGate a[0] cin
    let (rest, cout) ← addIncFrom c (Vector.ofFn fun i : Fin k => a[i.val + 1])
    pure (Vector.ofFn fun i : Fin (k + 1) =>
      if h : i.val = 0 then a[0] + cin else rest[i.val - 1]'(by omega), cout)

theorem addIncFrom_cost (cin : Wire) : ∀ {k : ℕ} (a : Word k),
    CostIs (addIncFrom cin a) ⟨k, k⟩
  | 0, _ => CostIs.pure _
  | k + 1, a =>
    costIs_eq
      (CostIs.bind (andGate_cost a[0] cin) fun c =>
       CostIs.bind (addIncFrom_cost c _) fun _ => CostIs.pure _)
      (by change (⟨1 + (k + 0), 1 + (k + 0)⟩ : Count) = ⟨k + 1, k + 1⟩; congr 1 <;> omega)

theorem addIncFrom_elab (cin : Wire) : ∀ {k : ℕ} (a : Word k),
    ElabSpec (addIncFrom cin a) k
  | 0, _ => ElabSpec.pure _
  | k + 1, a =>
    ElabSpec.eq
      (ElabSpec.bind (andGate_elab a[0] cin) fun c =>
       ElabSpec.bind (addIncFrom_elab c _) fun _ => ElabSpec.pure _)
      (by omega)

theorem addIncFrom_checked {aff : Prop} (cin : Wire) : ∀ {k : ℕ} (a : Word k),
    (aff → Affine cin) → (aff → GF2Core.AffineW a) →
    Checked aff (addIncFrom cin a) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, hc, _ => Checked.pure _ fun h => ⟨fun i hi => by omega, hc h⟩
  | k + 1, a, hc, ha =>
    Checked.bind (andGate_checked a[0] cin (fun h => ha h 0 (by omega)) hc) fun c hcand =>
    Checked.bind (addIncFrom_checked c _ hcand (fun h i hi => by
      simpa [Vector.getElem_ofFn] using ha h (i + 1) (by omega))) fun _ hrest =>
    Checked.pure _ fun h => ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]
      split_ifs with h0
      · exact affine_add (ha h 0 (by omega)) (hc h)
      · exact (hrest h).1 (i - 1) (by omega), (hrest h).2⟩

theorem addIncFrom_safe {n : ℕ} (cin : Wire) : ∀ {k : ℕ} (a : Word k),
    Reads n cin → ReadsW n a →
    Safe n (addIncFrom cin a) (fun m r => ReadsW m r.1 ∧ Reads m r.2)
  | 0, _, hc, _ => Safe.pure _ fun _ hm => ⟨fun i hi => by omega, hc.mono hm⟩
  | k + 1, a, hc, ha =>
    Safe.bind (andGate_safe a[0] cin (ha 0 (by omega)) hc) fun _ hm1 c hcand =>
    Safe.bind (addIncFrom_safe c _ hcand (fun i hi => by
      simpa [Vector.getElem_ofFn] using (ha (i + 1) (by omega)).mono hm1)) fun _ hm2 _ hrest =>
    Safe.pure _ fun _ hm3 => ⟨fun i hi => by
      simp only [Vector.getElem_ofFn]
      split_ifs with h0
      · exact reads_add' ((ha 0 (by omega)).mono (le_trans hm1 (le_trans hm2 hm3)))
          (hc.mono (le_trans hm1 (le_trans hm2 hm3)))
      · exact (hrest.1 (i - 1) (by omega)).mono hm3, hrest.2.mono hm3⟩

private theorem wordVal_eq_sum_dite (env : Environment K) {k : ℕ} (a : Word k) :
    wordVal env a = ∑ i ∈ Finset.range k,
      (if h : i < k then ((a[i]'h).eval env).val else 0) * 2 ^ i := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  simp [bitAt, hik, Vector.getElem?_eq_getElem, Vector.getElem_map]

private theorem wordVal_succ_split (env : Environment K) {k : ℕ} (a : Word (k + 1)) :
    wordVal env a = (a[0].eval env).val + 2 * wordVal env (Vector.ofFn fun i : Fin k => a[i.val + 1]) := by
  rw [wordVal_eq_sum_dite env a, wordVal_eq_sum_dite env _, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, show 0 < k + 1 by omega, ↓reduceDIte]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hik1 : i + 1 < k + 1 := by omega
  simp only [hik, hik1, ↓reduceDIte, Vector.getElem_ofFn, pow_succ']
  ring

private theorem bit_add_carry (x y : F p2) :
    (x + y).val + 2 * (x * y).val = x.val + y.val := by
  fin_cases x <;> fin_cases y <;> decide

theorem addIncFrom_sound (env : Environment K) (cin : Wire) : ∀ {k : ℕ} (a : Word k),
    soundJudge env (addIncFrom cin a) (fun r =>
      wordVal env r.1 + 2 ^ k * (r.2.eval env).val = wordVal env a + (cin.eval env).val)
  | 0, a => soundJudge.pure _ (by simp [wordVal_eq_sum_dite])
  | k + 1, a =>
    soundJudge.bind (andGate_sound env a[0] cin) fun c hc =>
    soundJudge.bind (addIncFrom_sound env c (Vector.ofFn fun i : Fin k => a[i.val + 1])) fun r hr =>
    soundJudge.pure _ (by
      rw [wordVal_succ_split env, wordVal_succ_split env a]
      have h0 : (Vector.ofFn fun i : Fin (k + 1) =>
          if h : i.val = 0 then a[0] + cin else r.1[i.val - 1]'(by omega))[0] = a[0] + cin := by
        simp [Vector.getElem_ofFn]
      have htail : (Vector.ofFn fun j : Fin k => (Vector.ofFn fun i : Fin (k + 1) =>
          if h : i.val = 0 then a[0] + cin else r.1[i.val - 1]'(by omega))[j.val + 1]) = r.1 := by
        ext j hj; simp [Vector.getElem_ofFn]
      rw [h0, htail]
      have hbit : ((a[0] + cin).eval env).val + 2 * (c.eval env).val = (a[0].eval env).val + (cin.eval env).val := by
        simpa [Expression.eval, hc] using bit_add_carry (a[0].eval env) (cin.eval env)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      rw [hpow]; linarith)

theorem addIncFrom_complete (env : ProverEnvironment K) (cin : Wire) : ∀ {k : ℕ} (a : Word k),
    completeJudge env (addIncFrom cin a) (fun r =>
      wordVal env.toEnvironment r.1 + 2 ^ k * (r.2.eval env.toEnvironment).val =
        wordVal env.toEnvironment a + (cin.eval env.toEnvironment).val)
  | 0, a => completeJudge.pure _ (by simp [wordVal_eq_sum_dite])
  | k + 1, a =>
    completeJudge.bind (andGate_complete env a[0] cin) fun c hc =>
    completeJudge.bind (addIncFrom_complete env c (Vector.ofFn fun i : Fin k => a[i.val + 1])) fun r hr =>
    completeJudge.pure _ (by
      rw [wordVal_succ_split env.toEnvironment, wordVal_succ_split env.toEnvironment a]
      have h0 : (Vector.ofFn fun i : Fin (k + 1) =>
          if h : i.val = 0 then a[0] + cin else r.1[i.val - 1]'(by omega))[0] = a[0] + cin := by
        simp [Vector.getElem_ofFn]
      have htail : (Vector.ofFn fun j : Fin k => (Vector.ofFn fun i : Fin (k + 1) =>
          if h : i.val = 0 then a[0] + cin else r.1[i.val - 1]'(by omega))[j.val + 1]) = r.1 := by
        ext j hj; simp [Vector.getElem_ofFn]
      rw [h0, htail]
      have hbit : ((a[0] + cin).eval env.toEnvironment).val + 2 * (c.eval env.toEnvironment).val =
          (a[0].eval env.toEnvironment).val + (cin.eval env.toEnvironment).val := by
        simpa [Expression.eval, hc] using bit_add_carry (a[0].eval env.toEnvironment) (cin.eval env.toEnvironment)
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      rw [hpow]; linarith)

def addBitAt1 {w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire) : Circuit K (Word w × Wire) := do
  let tail : Word (w - 1) := Vector.ofFn fun i : Fin (w - 1) => r[i.val + 1]'(by omega)
  let (tail', cout) ← addIncFrom bit1 tail
  pure (Vector.ofFn fun i : Fin w =>
    if h : i.val = 0 then r[0]'(by omega) else tail'[i.val - 1]'(by omega), cout)

theorem addBitAt1_cost {w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire) :
    CostIs (addBitAt1 hw r bit1) ⟨w - 1, w - 1⟩ :=
  costIs_eq (CostIs.bind (addIncFrom_cost bit1 _) fun _ => CostIs.pure _) (by simp [count_add_zero])

theorem addBitAt1_elab {w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire) :
    ElabSpec (addBitAt1 hw r bit1) (w - 1) :=
  ElabSpec.eq (ElabSpec.bind (addIncFrom_elab bit1 _) fun _ => ElabSpec.pure _) (Nat.add_zero _)

theorem addBitAt1_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire)
    (hr : aff → GF2Core.AffineW r) (hb : aff → Affine bit1) :
    Checked aff (addBitAt1 hw r bit1) (fun q => GF2Core.AffineW q.1 ∧ Affine q.2) :=
  Checked.bind (addIncFrom_checked bit1 _ hb (fun h i hi => by
    simpa [Vector.getElem_ofFn] using hr h (i + 1) (by omega))) fun _ hrest =>
  Checked.pure _ fun h => ⟨fun i hi => by
    simp only [Vector.getElem_ofFn]
    split_ifs with h0
    · exact hr h 0 (by omega)
    · exact (hrest h).1 (i - 1) (by omega), (hrest h).2⟩

theorem addBitAt1_safe {n w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire)
    (hr : ReadsW n r) (hb : Reads n bit1) :
    Safe n (addBitAt1 hw r bit1) (fun m q => ReadsW m q.1 ∧ Reads m q.2) :=
  Safe.bind (addIncFrom_safe bit1 _ hb (fun i hi => by
    simpa [Vector.getElem_ofFn] using hr (i + 1) (by omega))) fun _ _ _ hrest =>
  Safe.pure _ fun _ hm => ⟨fun i hi => by
    simp only [Vector.getElem_ofFn]
    split_ifs with h0
    · exact (hr 0 (by omega)).mono (by omega)
    · exact (hrest.1 (i - 1) (by omega)).mono hm, hrest.2.mono hm⟩

private theorem addBitAt1_eq (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (r : Word w)
    (tail' : Word (w - 1)) (cout bit1 : Wire)
    (h : wordVal env tail' + 2 ^ (w - 1) * (cout.eval env).val =
         wordVal env (Vector.ofFn fun i : Fin (w - 1) => r[i.val + 1]'(by omega)) + (bit1.eval env).val) :
    wordVal env (Vector.ofFn fun i : Fin w =>
      if h : i.val = 0 then r[0]'(by omega) else tail'[i.val - 1]'(by omega)) +
      2 ^ w * (cout.eval env).val = wordVal env r + 2 * (bit1.eval env).val := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0) with ⟨k, rfl⟩
  rw [wordVal_succ_split env, wordVal_succ_split env r]
  have h0 : (Vector.ofFn fun i : Fin (k + 1) =>
      if h : i.val = 0 then r[0]'(by omega) else tail'[i.val - 1]'(by omega))[0] = r[0] := by
    simp [Vector.getElem_ofFn]
  have htail : (Vector.ofFn fun j : Fin k => (Vector.ofFn fun i : Fin (k + 1) =>
      if h : i.val = 0 then r[0]'(by omega) else tail'[i.val - 1]'(by omega))[j.val + 1]) = tail' := by
    ext j hj; simp [Vector.getElem_ofFn]
  rw [h0, htail, pow_succ' 2 k]
  simp only [Nat.succ_sub_one] at h
  linarith

theorem addBitAt1_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire) :
    soundJudge env (addBitAt1 hw r bit1) (fun q =>
      wordVal env q.1 + 2 ^ w * (q.2.eval env).val = wordVal env r + 2 * (bit1.eval env).val) :=
  soundJudge.bind (addIncFrom_sound env bit1 _) fun t ht =>
  soundJudge.pure _ (addBitAt1_eq env hw r t.1 t.2 bit1 ht)

theorem addBitAt1_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (r : Word w) (bit1 : Wire) :
    completeJudge env (addBitAt1 hw r bit1) (fun q =>
      wordVal env.toEnvironment q.1 + 2 ^ w * (q.2.eval env.toEnvironment).val =
        wordVal env.toEnvironment r + 2 * (bit1.eval env.toEnvironment).val) :=
  completeJudge.bind (addIncFrom_complete env bit1 _) fun t ht =>
  completeJudge.pure _ (addBitAt1_eq env.toEnvironment hw r t.1 t.2 bit1 ht)

private theorem fermSubOpt_bits (aw bw : F p2) :
    (aw + bw).val + 2 * (((1 : F p2) + aw) + bw + ((1 : F p2) + aw) * bw).val =
      1 + ((1 : F p2) + aw).val + bw.val := by
  fin_cases aw <;> fin_cases bw <;> decide

private theorem fp2_val_cases (x : F p2) : x.val = 0 ∨ x.val = 1 := by
  fin_cases x <;> decide

private theorem fp2_val_le_one (x : F p2) : x.val ≤ 1 := by
  fin_cases x <;> decide

private theorem fp2_eq_zero_of_val (x : F p2) (h : x.val = 0) : x = 0 := by
  fin_cases x <;> first | rfl | exact absurd h (by decide)

private theorem fp2_eq_one_of_val (x : F p2) (h : x.val = 1) : x = 1 := by
  fin_cases x <;> first | rfl | exact absurd h (by decide)

private theorem fermSubOpt_word_val (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (r' : Word w) (c1 c2 both bNot0 : Wire)
    (hboth : both.eval env = c1.eval env * c2.eval env)
    (hbNot0 : bNot0.eval env = both.eval env * ((1 : F p2) + r'[0].eval env))
    (hsum_le : wordVal env r' + 2 ^ w * (c1.eval env).val + 2 ^ w * (c2.eval env).val ≤ 2 * 2 ^ w + 1) :
    (wordVal env (Vector.ofFn fun i : Fin (w + 1) =>
      if h : i.val = 0 then r'[0]'(by omega) + both
      else if h2 : i.val < w then r'[i.val] + bNot0
      else c1 + c2 + (both + bNot0)) : ℤ) ≡
      (wordVal env r' : ℤ) + 2 ^ w * ((c1.eval env).val : ℤ) + 2 ^ w * ((c2.eval env).val : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
  set vout : Word (w + 1) := Vector.ofFn fun i : Fin (w + 1) =>
    if h : i.val = 0 then r'[0]'(by omega) + both
    else if h2 : i.val < w then r'[i.val] + bNot0
    else c1 + c2 + (both + bNot0)
  have hc1_cases := fp2_val_cases (c1.eval env)
  have hc2_cases := fp2_val_cases (c2.eval env)
  by_cases h11 : (c1.eval env).val = 1 ∧ (c2.eval env).val = 1
  · have hc1e := fp2_eq_one_of_val _ h11.1
    have hc2e := fp2_eq_one_of_val _ h11.2
    have hbe : both.eval env = 1 := by rw [hboth, hc1e, hc2e, mul_one]
    have hrv_le : wordVal env r' ≤ 1 := by rw [h11.1, h11.2] at hsum_le; linarith
    have hri_zero : ∀ (i : ℕ) (hi : i < w), 1 ≤ i → (r'[i]'hi).eval env = 0 := by
      intro i hi hi1
      by_contra hne
      have h1v : (r'[i]'hi).eval env = 1 := by
        rcases fp2_val_cases ((r'[i]'hi).eval env) with h0 | h1
        · exact absurd (fp2_eq_zero_of_val _ h0) hne
        · exact fp2_eq_one_of_val _ h1
      have hge : 2 ^ i ≤ wordVal env r' := by
        rw [wordVal_eq_sum_dite]
        have hmem : i ∈ Finset.range w := Finset.mem_range.mpr hi
        have hle := Finset.single_le_sum
          (f := fun j => (if h : j < w then ((r'[j]'h).eval env).val else 0) * 2 ^ j)
          (fun _ _ => Nat.zero_le _) hmem
        simp only [hi, ↓reduceDIte, h1v, ZMod.val_one, one_mul] at hle
        exact hle
      have h2ge : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi1
      omega
    have hr0_cases : r'[0].eval env = 0 ∨ r'[0].eval env = 1 := by
      rcases fp2_val_cases (r'[0].eval env) with h0 | h1
      · exact Or.inl (fp2_eq_zero_of_val _ h0)
      · exact Or.inr (fp2_eq_one_of_val _ h1)
    rcases hr0_cases with hr0 | hr0
    · have hrv0 : wordVal env r' = 0 := by
        rw [wordVal_eq_sum_dite]
        apply Finset.sum_eq_zero; intro i hi
        have hiw : i < w := Finset.mem_range.mp hi
        by_cases h0 : i = 0
        · subst h0; simp [hw, hr0]
        · simp [hiw, hri_zero i hiw (by omega)]
      have hbn : bNot0.eval env = 1 := by rw [hbNot0, hbe, hr0]; decide
      have hvout : wordVal env vout = 2 ^ w - 1 := by
        rw [wordVal_eq_sum_dite]
        have hsum_all : ∀ i ∈ Finset.range (w + 1),
            (if h : i < w + 1 then ((vout[i]'h).eval env).val else 0) * 2 ^ i =
            if i < w then 2 ^ i else 0 := by
          intro i hi
          have hiw1 : i < w + 1 := Finset.mem_range.mp hi
          simp only [hiw1, ↓reduceDIte]
          by_cases h0 : i = 0
          · subst h0; simp [vout, Vector.getElem_ofFn, Expression.eval, show 0 < w by omega, hr0, hbe]; decide
          · by_cases hlt : i < w
            · simp [vout, Vector.getElem_ofFn, Expression.eval, h0, hlt,
                hri_zero i hlt (by omega), hbn]; decide
            · have heq : i = w := by omega
              subst i
              have hvalw : ((vout[w]'(by omega)).eval env) = 0 := by
                simp [vout, Vector.getElem_ofFn, Expression.eval, show ¬(w = 0) by omega,
                  hc1e, hc2e, hbe, hbn]
                decide
              simp [hvalw]
        rw [Finset.sum_congr rfl hsum_all, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt : (Finset.range (w + 1)).filter (· < w) = Finset.range w := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
        have hgeom : ∀ n, ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ']; have := Nat.one_le_pow n 2 (by decide); omega
        exact hgeom w
      rw [hvout, hrv0, h11.1, h11.2, Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      have h1w : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
      simp only [modVal]; zify [h1w]; ring
    · have hrv1 : wordVal env r' = 1 := by
        rw [wordVal_eq_sum_dite, Finset.sum_eq_single 0]
        · simp [show 0 < w by omega, hr0]; decide
        · intro i hi hne
          have hiw : i < w := Finset.mem_range.mp hi
          simp [hiw, hri_zero i hiw (by omega)]
        · intro h; simp [show 0 < w by omega] at h
      have hbn : bNot0.eval env = 0 := by rw [hbNot0, hbe, hr0]; decide
      have hvout : wordVal env vout = 2 ^ w := by
        rw [wordVal_eq_sum_dite, Finset.sum_eq_single w]
        · have hvalw : ((vout[w]'(by omega)).eval env) = 1 := by
            simp [vout, Vector.getElem_ofFn, Expression.eval, show ¬(w = 0) by omega,
              hc1e, hc2e, hbe, hbn]
            decide
          simp [hvalw]; decide
        · intro i hi hne
          have hiw1 : i < w + 1 := Finset.mem_range.mp hi
          have hlt : i < w := by omega
          simp only [hiw1, ↓reduceDIte]
          by_cases h0 : i = 0
          · subst h0
            have hval0 : ((vout[0]'(by omega)).eval env) = 0 := by
              simp [vout, Vector.getElem_ofFn, Expression.eval, hr0, hbe]; decide
            simp [hval0]
          · simp [vout, Vector.getElem_ofFn, Expression.eval, h0, hlt,
              hri_zero i hlt (by omega), hbn]
        · intro h; simp at h
      rw [hvout, hrv1, h11.1, h11.2, Int.modEq_iff_dvd]
      refine ⟨1, ?_⟩
      simp only [modVal]; push_cast; ring
  · have hbe : both.eval env = 0 := by
      rw [hboth]
      rcases hc1_cases with h1 | h1 <;> rcases hc2_cases with h2 | h2
      · simp [fp2_eq_zero_of_val _ h1]
      · simp [fp2_eq_zero_of_val _ h1]
      · simp [fp2_eq_zero_of_val _ h2]
      · exact absurd ⟨h1, h2⟩ h11
    have hbn : bNot0.eval env = 0 := by rw [hbNot0, hbe, zero_mul]
    have hvout : wordVal env vout = wordVal env r' + 2 ^ w * ((c1.eval env).val + (c2.eval env).val) := by
      rw [wordVal_eq_sum_dite env vout, wordVal_eq_sum_dite env r', Finset.sum_range_succ]
      have htop : (if h : w < w + 1 then ((vout[w]'h).eval env).val else 0) =
          (c1.eval env).val + (c2.eval env).val := by
        simp [vout, Vector.getElem_ofFn, Expression.eval, show ¬(w = 0) by omega, hbe, hbn]
        rcases hc1_cases with h1 | h1 <;> rcases hc2_cases with h2 | h2
        · simp [fp2_eq_zero_of_val _ h1, fp2_eq_zero_of_val _ h2]
        · simp [fp2_eq_zero_of_val _ h1, fp2_eq_one_of_val _ h2]
        · simp [fp2_eq_one_of_val _ h1, fp2_eq_zero_of_val _ h2]
        · exact absurd ⟨h1, h2⟩ h11
      have hlo : ∑ i ∈ Finset.range w, (if h : i < w + 1 then ((vout[i]'h).eval env).val else 0) * 2 ^ i =
          ∑ i ∈ Finset.range w, (if h : i < w then ((r'[i]'h).eval env).val else 0) * 2 ^ i := by
        apply Finset.sum_congr rfl; intro i hi
        have hiw : i < w := Finset.mem_range.mp hi
        simp only [show i < w + 1 by omega, hiw, ↓reduceDIte]
        by_cases h0 : i = 0
        · subst h0; simp [vout, Vector.getElem_ofFn, Expression.eval, hbe]
        · simp [vout, Vector.getElem_ofFn, Expression.eval, hiw, h0, hbn]
      rw [hlo, htop]; ring
    rw [hvout]; push_cast
    rw [show (wordVal env r' : ℤ) + 2 ^ w * ((c1.eval env).val + (c2.eval env).val) =
      (wordVal env r' : ℤ) + 2 ^ w * (c1.eval env).val + 2 ^ w * (c2.eval env).val by ring]

def fermSubOpt {w : ℕ} (hw : 1 ≤ w) (af bf : Word (w + 1)) : Circuit K (Word (w + 1)) := do
  let a : Wire := (1 : Wire) + af[w]
  let b : Wire := bf[w]
  let ab ← andGate a b
  let bit1 : Wire := a + b + ab
  let bit0 : Wire := af[w] + b
  let (r, c1) ← rippleAddCin (vpop af) (notWord (vpop bf)) bit0
  let (r', c2) ← addBitAt1 hw r bit1
  let both ← andGate c1 c2
  let bNot0 ← andGate both ((1 : Wire) + r'[0]'(by omega))
  pure (Vector.ofFn fun i : Fin (w + 1) =>
    if h : i.val = 0 then r'[0]'(by omega) + both
    else if h2 : i.val < w then r'[i.val] + bNot0
    else c1 + c2 + (both + bNot0))

def fermSubOptCost (w : ℕ) : Count := ⟨2 * w + 2, 2 * w + 2⟩
def fermSubOptElab (w : ℕ) : ℕ := 2 * w + 2

theorem fermSubOpt_cost {w : ℕ} (hw : 1 ≤ w) (af bf : Word (w + 1)) :
    CostIs (fermSubOpt hw af bf) (fermSubOptCost w) :=
  costIs_eq
    (CostIs.bind (andGate_cost _ _) fun _ =>
     CostIs.bind (rippleAddCin_cost _ _ _) fun _ =>
     CostIs.bind (addBitAt1_cost hw _ _) fun _ =>
     CostIs.bind (andGate_cost _ _) fun _ =>
     CostIs.bind (andGate_cost _ _) fun _ => CostIs.pure _)
    (by
      unfold fermSubOptCost
      change (⟨1 + (w + ((w - 1) + (1 + (1 + 0)))), 1 + (w + ((w - 1) + (1 + (1 + 0))))⟩ : Count) = _
      congr 1 <;> omega)

theorem fermSubOpt_elab {w : ℕ} (hw : 1 ≤ w) (af bf : Word (w + 1)) :
    ElabSpec (fermSubOpt hw af bf) (fermSubOptElab w) :=
  ElabSpec.eq
    (ElabSpec.bind (andGate_elab _ _) fun _ =>
     ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ =>
     ElabSpec.bind (addBitAt1_elab hw _ _) fun _ =>
     ElabSpec.bind (andGate_elab _ _) fun _ =>
     ElabSpec.bind (andGate_elab _ _) fun _ => ElabSpec.pure _)
    (by unfold fermSubOptElab; omega)

theorem fermSubOpt_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (af bf : Word (w + 1))
    (ha : aff → GF2Core.AffineW af) (hb : aff → GF2Core.AffineW bf) :
    Checked aff (fermSubOpt hw af bf) GF2Core.AffineW :=
  Checked.bind (andGate_checked _ _ (fun h => affine_add (affine_const 1) (ha h w (by omega))) (fun h => hb h w (by omega))) fun _ hab =>
  Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_vpop (ha h)) (fun h => affine_notWord (affine_vpop (hb h)))
    (fun h => affine_add (ha h w (by omega)) (hb h w (by omega)))) fun _ hr =>
  Checked.bind (addBitAt1_checked hw _ _ (fun h => (hr h).1)
    (fun h => affine_add (affine_add (affine_add (affine_const 1) (ha h w (by omega))) (hb h w (by omega))) (hab h))) fun _ hr' =>
  Checked.bind (andGate_checked _ _ (fun h => (hr h).2) (fun h => (hr' h).2)) fun _ hboth =>
  Checked.bind (andGate_checked _ _ hboth (fun h => affine_add (affine_const 1) ((hr' h).1 0 (by omega)))) fun _ hbNot0 =>
  Checked.pure _ fun h i hi => by
    simp only [Vector.getElem_ofFn]
    split_ifs with h0 h2
    · exact affine_add ((hr' h).1 0 (by omega)) (hboth h)
    · exact affine_add ((hr' h).1 i h2) (hbNot0 h)
    · exact affine_add (affine_add (hr h).2 (hr' h).2) (affine_add (hboth h) (hbNot0 h))

theorem fermSubOpt_safe {n w : ℕ} (hw : 1 ≤ w) (af bf : Word (w + 1))
    (ha : ReadsW n af) (hb : ReadsW n bf) :
    Safe n (fermSubOpt hw af bf) (fun m out => ReadsW m out) :=
  Safe.bind (andGate_safe _ _ (reads_add' (Reads.const _ 1) (ha w (by omega))) (hb w (by omega))) fun _ hm1 _ hab =>
  Safe.bind (rippleAddCin_safe _ _ _ (reads_vpop (fun i hi => (ha i hi).mono hm1))
    (reads_notWord (reads_vpop (fun i hi => (hb i hi).mono hm1)))
    (reads_add' ((ha w (by omega)).mono hm1) ((hb w (by omega)).mono hm1))) fun _ hm2 _ hr =>
  Safe.bind (addBitAt1_safe hw _ _ hr.1
    (reads_add' (reads_add' (reads_add' (Reads.const _ 1) ((ha w (by omega)).mono (le_trans hm1 hm2)))
      ((hb w (by omega)).mono (le_trans hm1 hm2))) (hab.mono hm2))) fun _ hm3 _ hr' =>
  Safe.bind (andGate_safe _ _ (hr.2.mono hm3) hr'.2) fun _ hm4 _ hboth =>
  Safe.bind (andGate_safe _ _ hboth (reads_add' (Reads.const _ 1) ((hr'.1 0 (by omega)).mono hm4))) fun _ hm5 _ hbNot0 =>
  Safe.pure _ fun _ hm6 i hi => by
    simp only [Vector.getElem_ofFn]
    split_ifs with h0 h2
    · exact reads_add' ((hr'.1 0 (by omega)).mono (le_trans hm4 (le_trans hm5 hm6))) (hboth.mono (le_trans hm5 hm6))
    · exact reads_add' ((hr'.1 i h2).mono (le_trans hm4 (le_trans hm5 hm6))) (hbNot0.mono hm6)
    · exact reads_add' (reads_add' (hr.2.mono (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))))
        (hr'.2.mono (le_trans hm4 (le_trans hm5 hm6)))) (reads_add' (hboth.mono (le_trans hm5 hm6)) (hbNot0.mono hm6))

theorem fermSubOpt_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (af bf : Word (w + 1)) :
    soundJudge env (fermSubOpt hw af bf) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env af : ℤ) - (wordVal env bf : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (andGate_sound env _ _) fun ab hab =>
  soundJudge.bind (rippleAddCin_sound env _ _ _) fun rc hrc =>
  soundJudge.bind (addBitAt1_sound env hw rc.1 _) fun r'c2 hr'c2 =>
  soundJudge.bind (andGate_sound env rc.2 r'c2.2) fun both hboth =>
  soundJudge.bind (andGate_sound env both ((1 : Wire) + r'c2.1[0]'(by omega))) fun bNot0 hbNot0 =>
  soundJudge.pure _ (by
    have hbits : ((af[w] + bf[w]).eval env).val +
        2 * ((((1 : Wire) + af[w]) + bf[w] + ab).eval env).val =
        1 + (((1 : Wire) + af[w]).eval env).val + (bf[w].eval env).val := by
      have ho : (((1 : Wire) + af[w]) + bf[w] + ab).eval env = ((1 : F p2) + af[w].eval env) + bf[w].eval env +
          ((1 : F p2) + af[w].eval env) * bf[w].eval env := by
        simp [Expression.eval, hab]
      rw [ho]; simpa [Expression.eval] using fermSubOpt_bits (af[w].eval env) (bf[w].eval env)
    have htot : wordVal env r'c2.1 + 2 ^ w * (rc.2.eval env).val + 2 ^ w * (r'c2.2.eval env).val =
        wordVal env (vpop af) + wordVal env (notWord (vpop bf)) + 1 +
          (((1 : Wire) + af[w]).eval env).val + (bf[w].eval env).val := by
      omega
    have hp_lt : wordVal env (vpop af) < 2 ^ w := wordVal_lt env _
    have hq_lt : wordVal env (notWord (vpop bf)) < 2 ^ w := wordVal_lt env _
    have ha_le := fp2_val_le_one (((1 : Wire) + af[w]).eval env)
    have hb_le := fp2_val_le_one (bf[w].eval env)
    have hsum_le : wordVal env r'c2.1 + 2 ^ w * (rc.2.eval env).val + 2 ^ w * (r'c2.2.eval env).val ≤ 2 * 2 ^ w + 1 := by
      omega
    have hval := fermSubOpt_word_val env hw r'c2.1 rc.2 r'c2.2 both bNot0 hboth
      (by simpa [Expression.eval] using hbNot0) hsum_le
    have hp := listWordSum_fermPosRows env hw af
    have hn := listWordSum_fermNegRows env hw bf
    have hpeq : listWordSum env (fermPosRows af) = (wordVal env (vpop af) : ℤ) + (((1 : Wire) + af[w]).eval env).val := by
      simp only [fermPosRows, listWordSum, wordVal_bit0Word env hw, add_zero]
    have hneq : listWordSum env (fermNegRows bf) = (wordVal env (notWord (vpop bf)) : ℤ) + (bf[w].eval env).val := by
      simp only [fermNegRows, listWordSum, wordVal_bit0Word env hw, add_zero]
    have htotZ : (wordVal env r'c2.1 : ℤ) + 2 ^ w * (rc.2.eval env).val + 2 ^ w * (r'c2.2.eval env).val =
        listWordSum env (fermPosRows af) + listWordSum env (fermNegRows bf) + 1 := by
      rw [hpeq, hneq]; exact_mod_cast (by omega : wordVal env r'c2.1 + 2 ^ w * (rc.2.eval env).val + 2 ^ w * (r'c2.2.eval env).val = wordVal env (vpop af) + (((1 : Wire) + af[w]).eval env).val + (wordVal env (notWord (vpop bf)) + (bf[w].eval env).val) + 1)
    have hsum_mod : listWordSum env (fermPosRows af) + listWordSum env (fermNegRows bf) + 1 ≡
        (wordVal env af : ℤ) - (wordVal env bf : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have h1 := (hp.add hn).add_right 1
      have hr : (wordVal env af : ℤ) + 1 + (-(wordVal env bf : ℤ) - 2) + 1 = (wordVal env af : ℤ) - (wordVal env bf : ℤ) := by ring
      rwa [hr] at h1
    exact (hval.trans (htotZ ▸ hsum_mod)))

theorem fermSubOpt_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (af bf : Word (w + 1)) :
    completeJudge env (fermSubOpt hw af bf) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ (wordVal env.toEnvironment af : ℤ) - (wordVal env.toEnvironment bf : ℤ)
        [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (andGate_complete env _ _) fun ab hab =>
  completeJudge.bind (rippleAddCin_complete env _ _ _) fun rc hrc =>
  completeJudge.bind (addBitAt1_complete env hw rc.1 _) fun r'c2 hr'c2 =>
  completeJudge.bind (andGate_complete env rc.2 r'c2.2) fun both hboth =>
  completeJudge.bind (andGate_complete env both ((1 : Wire) + r'c2.1[0]'(by omega))) fun bNot0 hbNot0 =>
  completeJudge.pure _ (by
    let E := env.toEnvironment
    have hbits : ((af[w] + bf[w]).eval E).val +
        2 * ((((1 : Wire) + af[w]) + bf[w] + ab).eval E).val =
        1 + (((1 : Wire) + af[w]).eval E).val + (bf[w].eval E).val := by
      have ho : (((1 : Wire) + af[w]) + bf[w] + ab).eval E = ((1 : F p2) + af[w].eval E) + bf[w].eval E +
          ((1 : F p2) + af[w].eval E) * bf[w].eval E := by
        change ((1 : F p2) + af[w].eval E) + bf[w].eval E + ab.eval E = _
        rw [hab]; rfl
      rw [ho]; simpa [Expression.eval] using fermSubOpt_bits (af[w].eval E) (bf[w].eval E)
    have hrc' : wordVal E (vpop af) + wordVal E (notWord (vpop bf)) + ((af[w] + bf[w]).eval E).val =
        wordVal E rc.1 + 2 ^ w * (rc.2.eval E).val := hrc
    have hr'c2' : wordVal E r'c2.1 + 2 ^ w * (r'c2.2.eval E).val =
        wordVal E rc.1 + 2 * ((((1 : Wire) + af[w]) + bf[w] + ab).eval E).val := hr'c2
    have htot : wordVal E r'c2.1 + 2 ^ w * (rc.2.eval E).val + 2 ^ w * (r'c2.2.eval E).val =
        wordVal E (vpop af) + wordVal E (notWord (vpop bf)) + 1 +
          (((1 : Wire) + af[w]).eval E).val + (bf[w].eval E).val := by
      omega
    have hp_lt : wordVal E (vpop af) < 2 ^ w := wordVal_lt E _
    have hq_lt : wordVal E (notWord (vpop bf)) < 2 ^ w := wordVal_lt E _
    have ha_le := fp2_val_le_one (((1 : Wire) + af[w]).eval E)
    have hb_le := fp2_val_le_one (bf[w].eval E)
    have hsum_le : wordVal E r'c2.1 + 2 ^ w * (rc.2.eval E).val + 2 ^ w * (r'c2.2.eval E).val ≤ 2 * 2 ^ w + 1 := by
      omega
    have hval := fermSubOpt_word_val E hw r'c2.1 rc.2 r'c2.2 both bNot0 hboth
      (by simpa [Expression.eval] using hbNot0) hsum_le
    have hp := listWordSum_fermPosRows E hw af
    have hn := listWordSum_fermNegRows E hw bf
    have hpeq : listWordSum E (fermPosRows af) = (wordVal E (vpop af) : ℤ) + (((1 : Wire) + af[w]).eval E).val := by
      simp only [fermPosRows, listWordSum, wordVal_bit0Word E hw, add_zero]
    have hneq : listWordSum E (fermNegRows bf) = (wordVal E (notWord (vpop bf)) : ℤ) + (bf[w].eval E).val := by
      simp only [fermNegRows, listWordSum, wordVal_bit0Word E hw, add_zero]
    have htotZ : (wordVal E r'c2.1 : ℤ) + 2 ^ w * (rc.2.eval E).val + 2 ^ w * (r'c2.2.eval E).val =
        listWordSum E (fermPosRows af) + listWordSum E (fermNegRows bf) + 1 := by
      rw [hpeq, hneq]; exact_mod_cast (by omega : wordVal E r'c2.1 + 2 ^ w * (rc.2.eval E).val + 2 ^ w * (r'c2.2.eval E).val = wordVal E (vpop af) + (((1 : Wire) + af[w]).eval E).val + (wordVal E (notWord (vpop bf)) + (bf[w].eval E).val) + 1)
    have hsum_mod : listWordSum E (fermPosRows af) + listWordSum E (fermNegRows bf) + 1 ≡
        (wordVal E af : ℤ) - (wordVal E bf : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have h1 := (hp.add hn).add_right 1
      have hr : (wordVal E af : ℤ) + 1 + (-(wordVal E bf : ℤ) - 2) + 1 = (wordVal E af : ℤ) - (wordVal E bf : ℤ) := by ring
      rwa [hr] at h1
    exact (hval.trans (htotZ ▸ hsum_mod)))


def pairSub : {ws : List ℕ} → AllPos ws → PairVec ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil, .nil => pure .nil
  | w :: _, hws, .cons am af ar, .cons bm bf br => do
    let m ← evalMersRows [am, notWord bm] 0
    let f ← fermSubOpt (hws w (List.mem_cons_self ..)) af bf
    let rest ← pairSub (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br
    return .cons m f rest

def pairSubCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalMersRowsCost w 2 0 + fermSubOptCost w + pairSubCost ws

def pairSubElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalMersRowsElab w 2 0 + fermSubOptElab w + pairSubElab ws

theorem pairSub_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : PairVec ws),
    CostIs (pairSub hws a b) (pairSubCost ws)
  | [], _, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar, .cons bm bf br =>
    costIs_eq
      (CostIs.bind (evalMersRows_cost [am, notWord bm] 0) fun _ =>
       CostIs.bind (fermSubOpt_cost (hws w (List.mem_cons_self ..)) af bf) fun _ =>
       CostIs.bind (pairSub_cost _ ar br) fun _ => CostIs.pure _)
      (by simp [pairSubCost, count_add_zero, count_add_assoc])

theorem pairSub_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : PairVec ws),
    ElabSpec (pairSub hws a b) (pairSubElab ws)
  | [], _, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar, .cons bm bf br =>
    ElabSpec.eq
      (ElabSpec.bind (evalMersRows_elab [am, notWord bm] 0) fun _ =>
       ElabSpec.bind (fermSubOpt_elab (hws w (List.mem_cons_self ..)) af bf) fun _ =>
       ElabSpec.bind (pairSub_elab _ ar br) fun _ => ElabSpec.pure _)
      (by simp [pairSubElab, add_assoc])

theorem pairSub_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws},
      (aff → PairAffine a) → (aff → PairAffine b) → Checked aff (pairSub hws a b) PairAffine
  | [], _, .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, ha, hb =>
    Checked.bind (evalMersRows_checked [am, notWord bm] 0 fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (ha h).1
      · exact affine_notWord (hb h).1) fun _ hm =>
    Checked.bind (fermSubOpt_checked (hws w (List.mem_cons_self ..)) af bf (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hf =>
    Checked.bind (pairSub_checked _ (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairSub_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws},
      PairReads n a → PairReads n b → Safe n (pairSub hws a b) (fun m v => PairReads m v)
  | [], _, .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, ha, hb =>
    Safe.bind (evalMersRows_safe [am, notWord bm] 0 fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact reads_notWord hb.1) fun _ hm1 m hm =>
    Safe.bind (fermSubOpt_safe (hws w (List.mem_cons_self ..)) af bf (fun i hi => (ha.2.1 i hi).mono hm1) (fun i hi => (hb.2.1 i hi).mono hm1)) fun _ hm2 f hf =>
    Safe.bind (pairSub_safe _ (pairReads_mono (le_trans hm1 hm2) ha.2.2)
      (pairReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       fun i hi => (hf i hi).mono (le_trans hm3 hm4),
       pairReads_mono hm4 hrest⟩

private theorem pairSub_mers_step (env : Environment K) {w : ℕ} {am bm : Word w} {va vb : ℤ}
    (ha : (wordVal env am : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)])
    (hb : (wordVal env bm : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env [am, notWord bm] - 0 ≡ va - vb [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum, add_zero, sub_zero]
  have h1 := ha.add ((wordVal_notWord_mers env bm).trans hb.neg)
  convert h1 using 1; ring

private theorem pairSub_ferm_step (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {af bf : Word (w + 1)} {va vb : ℤ}
    (ha : (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env bf : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (notWord (vpop bf) :: fermPosRows af) + ((bf[w].eval env).val : ℤ) - (-1) ≡ va - vb [ZMOD (modVal .ferm w : ℤ)] := by
  have hp := (listWordSum_fermPosRows env hw af).trans (ha.add_right 1)
  have hn := (listWordSum_fermNegRows env hw bf).trans (hb.neg.add_right (-2))
  have hneg_eq : listWordSum env (fermNegRows bf) = (wordVal env (notWord (vpop bf)) : ℤ) + ((bf[w].eval env).val : ℤ) := by
    simp only [fermNegRows, listWordSum, wordVal_bit0Word env hw, add_zero]
  have h1 := (hp.add (hneg_eq ▸ hn)).sub_right (-1)
  have hl : listWordSum env (notWord (vpop bf) :: fermPosRows af) + ((bf[w].eval env).val : ℤ) - -1 =
      listWordSum env (fermPosRows af) + ((wordVal env (notWord (vpop bf)) : ℤ) + ((bf[w].eval env).val : ℤ)) - -1 := by
    simp only [listWordSum]; ring
  have hr : va + 1 + (-vb + -2) - -1 = va - vb := by ring
  rw [hl, ← hr]; exact h1

theorem pairSub_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env a va → PairRepresents env b vb →
      soundJudge env (pairSub hws a b) (fun v => PairRepresents env v (va - vb))
  | [], _, .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) [am, notWord bm] 0) fun _ hm =>
    soundJudge.bind (fermSubOpt_sound env (hws w (List.mem_cons_self ..)) af bf) fun _ hf =>
    soundJudge.bind (pairSub_sound env _ ha.2.2 hb.2.2) fun _ hrest =>
    soundJudge.pure _ ⟨hm.trans (pairSub_mers_step env ha.1 hb.1),
      hf.trans (ha.2.1.sub hb.2.1), hrest⟩

theorem pairSub_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      completeJudge env (pairSub hws a b) (fun v => PairRepresents env.toEnvironment v (va - vb))
  | [], _, .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) [am, notWord bm] 0) fun _ hm =>
    completeJudge.bind (fermSubOpt_complete env (hws w (List.mem_cons_self ..)) af bf) fun _ hf =>
    completeJudge.bind (pairSub_complete env _ ha.2.2 hb.2.2) fun _ hrest =>
    completeJudge.pure _ ⟨hm.trans (pairSub_mers_step env.toEnvironment ha.1 hb.1),
      hf.trans (ha.2.1.sub hb.2.1), hrest⟩

def fermSub : {ws : List ℕ} → AllPos ws → FermVec ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil, .nil => pure .nil
  | w :: _, hws, .cons af ar, .cons bf br => do
    let f ← fermSubOpt (hws w (List.mem_cons_self ..)) af bf
    let rest ← fermSub (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br
    return .cons f rest

def fermSubCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => fermSubOptCost w + fermSubCost ws

def fermSubElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => fermSubOptElab w + fermSubElab ws

theorem fermSub_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : FermVec ws),
    CostIs (fermSub hws a b) (fermSubCost ws)
  | [], _, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar, .cons bf br =>
    costIs_eq
      (CostIs.bind (fermSubOpt_cost (hws w (List.mem_cons_self ..)) af bf) fun _ =>
       CostIs.bind (fermSub_cost _ ar br) fun _ => CostIs.pure _)
      (by simp [fermSubCost, fermPosRows, fermNegRows, count_add_zero])

theorem fermSub_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : FermVec ws),
    ElabSpec (fermSub hws a b) (fermSubElab ws)
  | [], _, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar, .cons bf br =>
    ElabSpec.eq
      (ElabSpec.bind (fermSubOpt_elab (hws w (List.mem_cons_self ..)) af bf) fun _ =>
       ElabSpec.bind (fermSub_elab _ ar br) fun _ => ElabSpec.pure _)
      (by simp [fermSubElab, fermPosRows, fermNegRows])

theorem fermSub_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws},
      (aff → FermAffine a) → (aff → FermAffine b) → Checked aff (fermSub hws a b) FermAffine
  | [], _, .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, .cons bf br, ha, hb =>
    Checked.bind (fermSubOpt_checked (hws w (List.mem_cons_self ..)) af bf (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hf =>
    Checked.bind (fermSub_checked _ (fun h => (ha h).2) (fun h => (hb h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermSub_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws},
      FermReads n a → FermReads n b → Safe n (fermSub hws a b) (fun m v => FermReads m v)
  | [], _, .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, .cons bf br, ha, hb =>
    Safe.bind (fermSubOpt_safe (hws w (List.mem_cons_self ..)) af bf ha.1 hb.1) fun _ hm1 f hf =>
    Safe.bind (fermSub_safe _ (fermReads_mono hm1 ha.2) (fermReads_mono hm1 hb.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 => ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermSub_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env a va → FermRepresents env b vb →
      soundJudge env (fermSub hws a b) (fun v => FermRepresents env v (va - vb))
  | [], _, .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, .cons bf br, va, vb, ha, hb =>
    soundJudge.bind (fermSubOpt_sound env (hws w (List.mem_cons_self ..)) af bf) fun _ hf =>
    soundJudge.bind (fermSub_sound env _ ha.2 hb.2) fun _ hrest =>
    soundJudge.pure _ ⟨hf.trans (ha.1.sub hb.1), hrest⟩

theorem fermSub_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      completeJudge env (fermSub hws a b) (fun v => FermRepresents env.toEnvironment v (va - vb))
  | [], _, .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, .cons bf br, va, vb, ha, hb =>
    completeJudge.bind (fermSubOpt_complete env (hws w (List.mem_cons_self ..)) af bf) fun _ hf =>
    completeJudge.bind (fermSub_complete env _ ha.2 hb.2) fun _ hrest =>
    completeJudge.pure _ ⟨hf.trans (ha.1.sub hb.1), hrest⟩

/-- Compute `a - b` in all 27 RNS moduli (~1K allocs total). -/
def rnsSub (a b : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2RowsCin (1 : Wire) [a.p2, notWord b.p2] 0
  let pairs ← pairSub pairWs_pos a.pairs b.pairs
  let ferms ← fermSub fermWs_pos a.ferms b.ferms
  return ⟨p2, pairs, ferms⟩

def rnsSubCost : Count :=
  evalPow2RowsCost pow2W 2 0 + pairSubCost pairWs + fermSubCost fermWs

def rnsSubElab : ℕ :=
  evalPow2RowsElab pow2W 2 0 + pairSubElab pairWs + fermSubElab fermWs

theorem rnsSub_cost (a b : RnsVal) : CostIs (rnsSub a b) rnsSubCost :=
  costIs_eq
    (CostIs.bind (evalPow2RowsCin_cost (1 : Wire) [a.p2, notWord b.p2] 0) fun _ =>
     CostIs.bind (pairSub_cost pairWs_pos a.pairs b.pairs) fun _ =>
     CostIs.bind (fermSub_cost fermWs_pos a.ferms b.ferms) fun _ => CostIs.pure _)
    (by simp [rnsSubCost, count_add_zero, count_add_assoc])

theorem rnsSub_elab (a b : RnsVal) : ElabSpec (rnsSub a b) rnsSubElab :=
  ElabSpec.eq
    (ElabSpec.bind (evalPow2RowsCin_elab (1 : Wire) [a.p2, notWord b.p2] 0) fun _ =>
     ElabSpec.bind (pairSub_elab pairWs_pos a.pairs b.pairs) fun _ =>
     ElabSpec.bind (fermSub_elab fermWs_pos a.ferms b.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsSubElab, add_assoc])

theorem rnsSub_checked {aff : Prop} {a b : RnsVal} (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) :
    Checked aff (rnsSub a b) RnsAffine :=
  Checked.bind (evalPow2RowsCin_checked (1 : Wire) [a.p2, notWord b.p2] 0 (fun _ => affine_const 1) fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (ha h).1
    · exact affine_notWord (hb h).1) fun _ hp2 =>
  Checked.bind (pairSub_checked pairWs_pos (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hp =>
  Checked.bind (fermSub_checked fermWs_pos (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hf =>
  Checked.pure _ fun h => ⟨hp2 h, hp h, hf h⟩

theorem rnsSub_safe {n : ℕ} {a b : RnsVal} (ha : RnsReads n a) (hb : RnsReads n b) :
    Safe n (rnsSub a b) (fun m v => RnsReads m v) :=
  Safe.bind (evalPow2RowsCin_safe (1 : Wire) [a.p2, notWord b.p2] 0 (Reads.const n 1) fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha.1
    · exact reads_notWord hb.1) fun _ hm1 p2 hp2 =>
  Safe.bind (pairSub_safe pairWs_pos (pairReads_mono hm1 ha.2.1) (pairReads_mono hm1 hb.2.1)) fun _ hm2 pairs hp =>
  Safe.bind (fermSub_safe fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)
    (fermReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 ferms hf =>
  Safe.pure _ fun _ hm4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
     pairReads_mono (le_trans hm3 hm4) hp,
     fermReads_mono hm4 hf⟩

private theorem rnsSub_pow2_step (env : Environment K) {a b : Word pow2W} {va vb : ℤ}
    (ha : (wordVal env a : ℤ) ≡ va [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hb : (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .pow2 pow2W : ℤ)]) :
    listWordSum env [a, notWord b] + ((((1 : Wire).eval env).val : ℤ)) - 0 ≡ va - vb [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  simp only [listWordSum, add_zero, sub_zero, Expression.eval, ZMod.val_one]
  have h1 := (ha.add ((wordVal_notWord_pow2 env b).trans (hb.neg.sub_right 1))).add_right 1
  rwa [show va + (-vb - 1) + 1 = va - vb by ring] at h1

theorem rnsSub_sound (env : Environment K) {a b : RnsVal} {va vb : ℤ}
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) :
    soundJudge env (rnsSub a b) (fun v => RnsRepresents env v (va - vb)) :=
  soundJudge.bind (evalPow2RowsCin_sound env pow2W_pos (1 : Wire) [a.p2, notWord b.p2] 0) fun _ hp2 =>
  soundJudge.bind (pairSub_sound env pairWs_pos ha.2.1 hb.2.1) fun _ hp =>
  soundJudge.bind (fermSub_sound env fermWs_pos ha.2.2 hb.2.2) fun _ hf =>
  soundJudge.pure _ ⟨hp2.trans (rnsSub_pow2_step env ha.1 hb.1), hp, hf⟩

theorem rnsSub_complete (env : ProverEnvironment K) {a b : RnsVal} {va vb : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (rnsSub a b) (fun v => RnsRepresents env.toEnvironment v (va - vb)) :=
  completeJudge.bind (evalPow2RowsCin_complete env pow2W_pos (1 : Wire) [a.p2, notWord b.p2] 0) fun _ hp2 =>
  completeJudge.bind (pairSub_complete env pairWs_pos ha.2.1 hb.2.1) fun _ hp =>
  completeJudge.bind (fermSub_complete env fermWs_pos ha.2.2 hb.2.2) fun _ hf =>
  completeJudge.pure _ ⟨hp2.trans (rnsSub_pow2_step env.toEnvironment ha.1 hb.1), hp, hf⟩

/-! ## 6. RNS Multiply-Subtract (`rnsMulSub a b c` computes `a * b - c`) -/

def pairMulSub : {ws : List ℕ} → AllPos ws → PairVec ws → PairVec ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil, .nil, .nil => pure .nil
  | w :: _, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let mrows ← mulMersRowsNoBias am bm
    let m ← evalMersRows (notWord cm :: mrows) 0
    let frows ← signedMulFermRows af bf
    let f ← evalFermRowsCin cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2)
    let rest ← pairMulSub (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br cr
    return .cons m f rest

def pairMulSubCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws =>
    ⟨mulMersAndsNoBias w, mulMersAndsNoBias w⟩ + evalMersRowsCost w (mulMersRowCountOpt w + 1) 0 +
    ⟨signedMulFermAnds w, signedMulFermAnds w⟩ + evalFermRowsCost w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2) +
    pairMulSubCost ws

def pairMulSubElab : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    mulMersAndsNoBias w + evalMersRowsElab w (mulMersRowCountOpt w + 1) 0 +
    signedMulFermAnds w + evalFermRowsElab w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2) +
    pairMulSubElab ws

theorem pairMulSub_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b c : PairVec ws),
    CostIs (pairMulSub hws a b c) (pairMulSubCost ws)
  | [], _, .nil, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq
      (costIs_bind_pred (mulMersRowsNoBias_cost am bm) (mulMersRowsNoBias_output_len am bm) fun mrows hml =>
       CostIs.bind (costIs_eq (c₂ := evalMersRowsCost w (mulMersRowCountOpt w + 1) 0) (evalMersRows_cost (notWord cm :: mrows) 0) (by simp [hml, Nat.add_comm])) fun _ =>
       costIs_bind_pred (signedMulFermRows_cost af bf) (signedMulFermRows_output_len af bf) fun frows hfl =>
       CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2)) (evalFermRowsCin_cost cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2))
         (by simp only [List.length_cons, hfl])) fun _ =>
       CostIs.bind (pairMulSub_cost _ ar br cr) fun _ => CostIs.pure _)
      (by simp [pairMulSubCost, count_add_zero, count_add_assoc])

theorem pairMulSub_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b c : PairVec ws),
    ElabSpec (pairMulSub hws a b c) (pairMulSubElab ws)
  | [], _, .nil, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ElabSpec.eq
      (elabSpec_bind_pred (mulMersRowsNoBias_elab am bm) (mulMersRowsNoBias_output_len am bm) fun mrows hml =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalMersRowsElab w (mulMersRowCountOpt w + 1) 0) (evalMersRows_elab (notWord cm :: mrows) 0) (by simp [hml, Nat.add_comm])) fun _ =>
       elabSpec_bind_pred (signedMulFermRows_elab af bf) (signedMulFermRows_output_len af bf) fun frows hfl =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2)) (evalFermRowsCin_elab cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2))
         (by simp only [List.length_cons, hfl])) fun _ =>
       ElabSpec.bind (pairMulSub_elab _ ar br cr) fun _ => ElabSpec.pure _)
      (by simp [pairMulSubElab, add_assoc])

theorem pairMulSub_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : PairVec ws},
      (aff → PairAffine a) → (aff → PairAffine b) → (aff → PairAffine c) →
      Checked aff (pairMulSub hws a b c) PairAffine
  | [], _, .nil, .nil, .nil, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr, ha, hb, hc =>
    Checked.bind (mulMersRowsNoBias_checked am bm (fun h => (ha h).1) (fun h => (hb h).1)) fun mrows hmrows =>
    Checked.bind (evalMersRows_checked (notWord cm :: mrows) 0 fun h x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact affine_notWord (hc h).1
      · exact (hmrows h).2 x hx) fun _ hm =>
    Checked.bind (signedMulFermRows_checked af bf (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun frows hfrows =>
    Checked.bind (evalFermRowsCin_checked cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2)
      (fun h => (hc h).2.1 w (by omega)) fun h x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact affine_notWord (affine_vpop (hc h).2.1)
      · exact (hfrows h).2 x hx) fun _ hf =>
    Checked.bind (pairMulSub_checked _ (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hc h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairMulSub_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : PairVec ws},
      PairReads n a → PairReads n b → PairReads n c →
      Safe n (pairMulSub hws a b c) (fun m v => PairReads m v)
  | [], _, .nil, .nil, .nil, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr, ha, hb, hc =>
    Safe.bind (mulMersRowsNoBias_safe am bm ha.1 hb.1) fun _ hm1 mrows hmrows =>
    Safe.bind (evalMersRows_safe (notWord cm :: mrows) 0 fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact reads_notWord (fun i hi => (hc.1 i hi).mono hm1)
      · exact hmrows.2 x hx) fun _ hm2 m hm =>
    Safe.bind (signedMulFermRows_safe af bf
      (fun i hi => (ha.2.1 i hi).mono (le_trans hm1 hm2))
      (fun i hi => (hb.2.1 i hi).mono (le_trans hm1 hm2))) fun _ hm3 frows hfrows =>
    Safe.bind (evalFermRowsCin_safe cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2)
      ((hc.2.1 w (by omega)).mono (le_trans hm1 (le_trans hm2 hm3))) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact reads_notWord (reads_vpop (fun i hi => (hc.2.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))))
      · exact hfrows.2 x hx) fun _ hm4 f hf =>
    Safe.bind (pairMulSub_safe _
      (pairReads_mono (le_trans hm1 (le_trans hm2 (le_trans hm3 hm4))) ha.2.2)
      (pairReads_mono (le_trans hm1 (le_trans hm2 (le_trans hm3 hm4))) hb.2.2)
      (pairReads_mono (le_trans hm1 (le_trans hm2 (le_trans hm3 hm4))) hc.2.2)) fun _ hm5 rest hrest =>
    Safe.pure _ fun _ hm6 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))),
       fun i hi => (hf i hi).mono (le_trans hm5 hm6),
       pairReads_mono hm6 hrest⟩

private theorem pairMulSub_mers_step (env : Environment K) {w : ℕ}
    {am bm cm : Word w} {mrows : List (Word w)} {va vb vc : ℤ}
    (ha : (wordVal env am : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)])
    (hb : (wordVal env bm : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)])
    (hc : (wordVal env cm : ℤ) ≡ vc [ZMOD (modVal .mers w : ℤ)])
    (hmr : listWordSum env mrows ≡ (wordVal env am : ℤ) * (wordVal env bm : ℤ) [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env (notWord cm :: mrows) - 0 ≡ va * vb - vc [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum, sub_zero]
  have h1 := ((wordVal_notWord_mers env cm).trans hc.neg).add (hmr.trans (ha.mul hb))
  convert h1 using 1 <;> ring

private theorem pairMulSub_ferm_step (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {af bf cf : Word (w + 1)} {frows : List (Word w)} {va vb vc : ℤ}
    (ha : (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env bf : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hc : (wordVal env cf : ℤ) ≡ vc [ZMOD (modVal .ferm w : ℤ)])
    (hfr : listWordSum env frows ≡ (wordVal env af : ℤ) * (wordVal env bf : ℤ) + signedMulFermBias w [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (notWord (vpop cf) :: frows) + ((cf[w].eval env).val : ℤ) - (signedMulFermBias w - 2) ≡ va * vb - vc [ZMOD (modVal .ferm w : ℤ)] := by
  have hn := (listWordSum_fermNegRows env hw cf).trans (hc.neg.add_right (-2))
  have hneg_eq : listWordSum env (fermNegRows cf) = (wordVal env (notWord (vpop cf)) : ℤ) + ((cf[w].eval env).val : ℤ) := by
    simp only [fermNegRows, listWordSum, wordVal_bit0Word env hw, add_zero]
  have hm := hfr.trans ((ha.mul hb).add_right (signedMulFermBias w))
  have h1 := ((hneg_eq ▸ hn).add hm).sub_right (signedMulFermBias w - 2)
  have hl : listWordSum env (notWord (vpop cf) :: frows) + ((cf[w].eval env).val : ℤ) - (signedMulFermBias w - 2) =
      ((wordVal env (notWord (vpop cf)) : ℤ) + ((cf[w].eval env).val : ℤ)) + listWordSum env frows - (signedMulFermBias w - 2) := by
    simp only [listWordSum]; ring
  have hr : -vc + -2 + (va * vb + signedMulFermBias w) - (signedMulFermBias w - 2) = va * vb - vc := by ring
  rw [hl, ← hr]; exact h1

theorem pairMulSub_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : PairVec ws} {va vb vc : ℤ},
      PairRepresents env a va → PairRepresents env b vb → PairRepresents env c vc →
      soundJudge env (pairMulSub hws a b c) (fun v => PairRepresents env v (va * vb - vc))
  | [], _, .nil, .nil, .nil, _, _, _, _, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr, va, vb, vc, ha, hb, hc =>
    soundJudge.bind (mulMersRowsNoBias_sound env am bm) fun _ ⟨_, hmr⟩ =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) _ 0) fun _ hm =>
    soundJudge.bind (signedMulFermRows_sound env (hws w (List.mem_cons_self ..)) af bf) fun _ ⟨_, hfr⟩ =>
    soundJudge.bind (evalFermRowsCin_sound env (hws w (List.mem_cons_self ..)) cf[w] _ (signedMulFermBias w - 2)) fun _ hf =>
    soundJudge.bind (pairMulSub_sound env _ ha.2.2 hb.2.2 hc.2.2) fun _ hrest =>
    soundJudge.pure _ ⟨hm.trans (pairMulSub_mers_step env ha.1 hb.1 hc.1 hmr),
      hf.trans (pairMulSub_ferm_step env (hws w (List.mem_cons_self ..)) ha.2.1 hb.2.1 hc.2.1 hfr), hrest⟩

theorem pairMulSub_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : PairVec ws} {va vb vc : ℤ},
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb → PairRepresents env.toEnvironment c vc →
      completeJudge env (pairMulSub hws a b c) (fun v => PairRepresents env.toEnvironment v (va * vb - vc))
  | [], _, .nil, .nil, .nil, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons cm cf cr, va, vb, vc, ha, hb, hc =>
    completeJudge.bind (mulMersRowsNoBias_complete env am bm) fun _ ⟨_, hmr⟩ =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) _ 0) fun _ hm =>
    completeJudge.bind (signedMulFermRows_complete env (hws w (List.mem_cons_self ..)) af bf) fun _ ⟨_, hfr⟩ =>
    completeJudge.bind (evalFermRowsCin_complete env (hws w (List.mem_cons_self ..)) cf[w] _ (signedMulFermBias w - 2)) fun _ hf =>
    completeJudge.bind (pairMulSub_complete env _ ha.2.2 hb.2.2 hc.2.2) fun _ hrest =>
    completeJudge.pure _ ⟨hm.trans (pairMulSub_mers_step env.toEnvironment ha.1 hb.1 hc.1 hmr),
      hf.trans (pairMulSub_ferm_step env.toEnvironment (hws w (List.mem_cons_self ..)) ha.2.1 hb.2.1 hc.2.1 hfr), hrest⟩

def fermMulSub : {ws : List ℕ} → AllPos ws → FermVec ws → FermVec ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil, .nil, .nil => pure .nil
  | w :: _, hws, .cons af ar, .cons bf br, .cons cf cr => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let frows ← signedMulFermRows af bf
    let f ← evalFermRowsCin cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2)
    let rest ← fermMulSub (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br cr
    return .cons f rest

def fermMulSubCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws =>
    ⟨signedMulFermAnds w, signedMulFermAnds w⟩ + evalFermRowsCost w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2) +
    fermMulSubCost ws

def fermMulSubElab : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    signedMulFermAnds w + evalFermRowsElab w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2) +
    fermMulSubElab ws

theorem fermMulSub_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b c : FermVec ws),
    CostIs (fermMulSub hws a b c) (fermMulSubCost ws)
  | [], _, .nil, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar, .cons bf br, .cons cf cr => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq
      (costIs_bind_pred (signedMulFermRows_cost af bf) (signedMulFermRows_output_len af bf) fun frows hfl =>
       CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2)) (evalFermRowsCin_cost cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2))
         (by simp only [List.length_cons, hfl])) fun _ =>
       CostIs.bind (fermMulSub_cost _ ar br cr) fun _ => CostIs.pure _)
      (by simp [fermMulSubCost, count_add_zero, count_add_assoc])

theorem fermMulSub_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b c : FermVec ws),
    ElabSpec (fermMulSub hws a b c) (fermMulSubElab ws)
  | [], _, .nil, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar, .cons bf br, .cons cf cr => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ElabSpec.eq
      (elabSpec_bind_pred (signedMulFermRows_elab af bf) (signedMulFermRows_output_len af bf) fun frows hfl =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (signedMulFermRowCount w + 1) (signedMulFermBias w - 2)) (evalFermRowsCin_elab cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2))
         (by simp only [List.length_cons, hfl])) fun _ =>
       ElabSpec.bind (fermMulSub_elab _ ar br cr) fun _ => ElabSpec.pure _)
      (by simp [fermMulSubElab, add_assoc])

theorem fermMulSub_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : FermVec ws},
      (aff → FermAffine a) → (aff → FermAffine b) → (aff → FermAffine c) →
      Checked aff (fermMulSub hws a b c) FermAffine
  | [], _, .nil, .nil, .nil, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons cf cr, ha, hb, hc =>
    Checked.bind (signedMulFermRows_checked af bf (fun h => (ha h).1) (fun h => (hb h).1)) fun frows hfrows =>
    Checked.bind (evalFermRowsCin_checked cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2)
      (fun h => (hc h).1 w (by omega)) fun h x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact affine_notWord (affine_vpop (hc h).1)
      · exact (hfrows h).2 x hx) fun _ hf =>
    Checked.bind (fermMulSub_checked _ (fun h => (ha h).2) (fun h => (hb h).2) (fun h => (hc h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermMulSub_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : FermVec ws},
      FermReads n a → FermReads n b → FermReads n c →
      Safe n (fermMulSub hws a b c) (fun m v => FermReads m v)
  | [], _, .nil, .nil, .nil, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons cf cr, ha, hb, hc =>
    Safe.bind (signedMulFermRows_safe af bf ha.1 hb.1) fun _ hm1 frows hfrows =>
    Safe.bind (evalFermRowsCin_safe cf[w] (notWord (vpop cf) :: frows) (signedMulFermBias w - 2)
      ((hc.1 w (by omega)).mono hm1) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact reads_notWord (reads_vpop (fun i hi => (hc.1 i hi).mono hm1))
      · exact hfrows.2 x hx) fun _ hm2 f hf =>
    Safe.bind (fermMulSub_safe _ (fermReads_mono (le_trans hm1 hm2) ha.2)
      (fermReads_mono (le_trans hm1 hm2) hb.2) (fermReads_mono (le_trans hm1 hm2) hc.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 => ⟨fun i hi => (hf i hi).mono (le_trans hm3 hm4), fermReads_mono hm4 hrest⟩

theorem fermMulSub_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : FermVec ws} {va vb vc : ℤ},
      FermRepresents env a va → FermRepresents env b vb → FermRepresents env c vc →
      soundJudge env (fermMulSub hws a b c) (fun v => FermRepresents env v (va * vb - vc))
  | [], _, .nil, .nil, .nil, _, _, _, _, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons cf cr, va, vb, vc, ha, hb, hc =>
    soundJudge.bind (signedMulFermRows_sound env (hws w (List.mem_cons_self ..)) af bf) fun _ ⟨_, hfr⟩ =>
    soundJudge.bind (evalFermRowsCin_sound env (hws w (List.mem_cons_self ..)) cf[w] _ (signedMulFermBias w - 2)) fun _ hf =>
    soundJudge.bind (fermMulSub_sound env _ ha.2 hb.2 hc.2) fun _ hrest =>
    soundJudge.pure _ ⟨hf.trans (pairMulSub_ferm_step env (hws w (List.mem_cons_self ..)) ha.1 hb.1 hc.1 hfr), hrest⟩

theorem fermMulSub_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b c : FermVec ws} {va vb vc : ℤ},
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb → FermRepresents env.toEnvironment c vc →
      completeJudge env (fermMulSub hws a b c) (fun v => FermRepresents env.toEnvironment v (va * vb - vc))
  | [], _, .nil, .nil, .nil, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons cf cr, va, vb, vc, ha, hb, hc =>
    completeJudge.bind (signedMulFermRows_complete env (hws w (List.mem_cons_self ..)) af bf) fun _ ⟨_, hfr⟩ =>
    completeJudge.bind (evalFermRowsCin_complete env (hws w (List.mem_cons_self ..)) cf[w] _ (signedMulFermBias w - 2)) fun _ hf =>
    completeJudge.bind (fermMulSub_complete env _ ha.2 hb.2 hc.2) fun _ hrest =>
    completeJudge.pure _ ⟨hf.trans (pairMulSub_ferm_step env.toEnvironment (hws w (List.mem_cons_self ..)) ha.1 hb.1 hc.1 hfr), hrest⟩

/-- Compute `a * b - c` in all 27 RNS moduli (used for deferred `Y_i = lam * (x1 - x2) - Y_{i-1}`). -/
def rnsMulSub (a b c : RnsVal) : Circuit K RnsVal := do
  let prows ← xorMulPow2Rows a.p2 b.p2
  let p2 ← evalPow2RowsCin (1 : Wire) (notWord c.p2 :: prows) 0
  let pairs ← pairMulSub pairWs_pos a.pairs b.pairs c.pairs
  let ferms ← fermMulSub fermWs_pos a.ferms b.ferms c.ferms
  return ⟨p2, pairs, ferms⟩

def rnsMulSubCost : Count :=
  ⟨xorMulPow2Cost pow2W, xorMulPow2Cost pow2W⟩ + evalPow2RowsCost pow2W (xorMulPow2RowCount pow2W + 1) 0 +
  pairMulSubCost pairWs + fermMulSubCost fermWs

def rnsMulSubElab : ℕ :=
  xorMulPow2Cost pow2W + evalPow2RowsElab pow2W (xorMulPow2RowCount pow2W + 1) 0 +
  pairMulSubElab pairWs + fermMulSubElab fermWs

theorem rnsMulSub_cost (a b c : RnsVal) : CostIs (rnsMulSub a b c) rnsMulSubCost :=
  costIs_eq
    (costIs_bind_pred (xorMulPow2Rows_cost a.p2 b.p2) (xorMulPow2Rows_output_len a.p2 b.p2) fun prows hpl =>
     CostIs.bind (costIs_eq (c₂ := evalPow2RowsCost pow2W (xorMulPow2RowCount pow2W + 1) 0) (evalPow2RowsCin_cost (1 : Wire) (notWord c.p2 :: prows) 0) (by simp [hpl])) fun _ =>
     CostIs.bind (pairMulSub_cost pairWs_pos a.pairs b.pairs c.pairs) fun _ =>
     CostIs.bind (fermMulSub_cost fermWs_pos a.ferms b.ferms c.ferms) fun _ => CostIs.pure _)
    (by simp [rnsMulSubCost, count_add_zero, count_add_assoc])

theorem rnsMulSub_elab (a b c : RnsVal) : ElabSpec (rnsMulSub a b c) rnsMulSubElab :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorMulPow2Rows_elab a.p2 b.p2) (xorMulPow2Rows_output_len a.p2 b.p2) fun prows hpl =>
     ElabSpec.bind (ElabSpec.eq (l₂ := evalPow2RowsElab pow2W (xorMulPow2RowCount pow2W + 1) 0) (evalPow2RowsCin_elab (1 : Wire) (notWord c.p2 :: prows) 0) (by simp [hpl])) fun _ =>
     ElabSpec.bind (pairMulSub_elab pairWs_pos a.pairs b.pairs c.pairs) fun _ =>
     ElabSpec.bind (fermMulSub_elab fermWs_pos a.ferms b.ferms c.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsMulSubElab, add_assoc])

theorem rnsMulSub_checked {aff : Prop} {a b c : RnsVal}
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) (hc : aff → RnsAffine c) :
    Checked aff (rnsMulSub a b c) RnsAffine :=
  Checked.bind (xorMulPow2Rows_checked a.p2 b.p2 (fun h => (ha h).1) (fun h => (hb h).1)) fun prows hprows =>
  Checked.bind (evalPow2RowsCin_checked (1 : Wire) (notWord c.p2 :: prows) 0 (fun _ => affine_const 1) fun h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact affine_notWord (hc h).1
    · exact (hprows h).2 x hx) fun _ hp2 =>
  Checked.bind (pairMulSub_checked pairWs_pos (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hc h).2.1)) fun _ hp =>
  Checked.bind (fermMulSub_checked fermWs_pos (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hc h).2.2)) fun _ hf =>
  Checked.pure _ fun h => ⟨hp2 h, hp h, hf h⟩

theorem rnsMulSub_safe {n : ℕ} {a b c : RnsVal}
    (ha : RnsReads n a) (hb : RnsReads n b) (hc : RnsReads n c) :
    Safe n (rnsMulSub a b c) (fun m v => RnsReads m v) :=
  Safe.bind (xorMulPow2Rows_safe a.p2 b.p2 ha.1 hb.1) fun _ hm1 prows hprows =>
  Safe.bind (evalPow2RowsCin_safe (1 : Wire) (notWord c.p2 :: prows) 0 (Reads.const _ 1) fun x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact reads_notWord (fun i hi => (hc.1 i hi).mono hm1)
    · exact hprows.2 x hx) fun _ hm2 p2 hp2 =>
  Safe.bind (pairMulSub_safe pairWs_pos
    (pairReads_mono (le_trans hm1 hm2) ha.2.1)
    (pairReads_mono (le_trans hm1 hm2) hb.2.1)
    (pairReads_mono (le_trans hm1 hm2) hc.2.1)) fun _ hm3 pairs hp =>
  Safe.bind (fermMulSub_safe fermWs_pos
    (fermReads_mono (le_trans hm1 (le_trans hm2 hm3)) ha.2.2)
    (fermReads_mono (le_trans hm1 (le_trans hm2 hm3)) hb.2.2)
    (fermReads_mono (le_trans hm1 (le_trans hm2 hm3)) hc.2.2)) fun _ hm4 ferms hf =>
  Safe.pure _ fun _ hm5 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm3 (le_trans hm4 hm5)),
     pairReads_mono (le_trans hm4 hm5) hp,
     fermReads_mono hm5 hf⟩

private theorem rnsMulSub_pow2_step (env : Environment K) {a b c : Word pow2W}
    {prows : List (Word pow2W)} {va vb vc : ℤ}
    (ha : (wordVal env a : ℤ) ≡ va [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hb : (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hc : (wordVal env c : ℤ) ≡ vc [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hpr : listWordSum env prows ≡ (wordVal env a : ℤ) * (wordVal env b : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)]) :
    listWordSum env (notWord c :: prows) + (((1 : Wire).eval env).val : ℤ) - 0 ≡ va * vb - vc [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  simp only [listWordSum, sub_zero, Expression.eval, ZMod.val_one]
  have h1 := (((wordVal_notWord_pow2 env c).trans (hc.neg.sub_right 1)).add (hpr.trans (ha.mul hb))).add_right 1
  rwa [show -vc - 1 + va * vb + 1 = va * vb - vc by ring] at h1

theorem rnsMulSub_sound (env : Environment K) {a b c : RnsVal} {va vb vc : ℤ}
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) (hc : RnsRepresents env c vc) :
    soundJudge env (rnsMulSub a b c) (fun v => RnsRepresents env v (va * vb - vc)) :=
  soundJudge.bind (xorMulPow2Rows_sound env a.p2 b.p2) fun _ ⟨_, hpr⟩ =>
  soundJudge.bind (evalPow2RowsCin_sound env pow2W_pos (1 : Wire) _ 0) fun _ hp2 =>
  soundJudge.bind (pairMulSub_sound env pairWs_pos ha.2.1 hb.2.1 hc.2.1) fun _ hp =>
  soundJudge.bind (fermMulSub_sound env fermWs_pos ha.2.2 hb.2.2 hc.2.2) fun _ hf =>
  soundJudge.pure _ ⟨hp2.trans (rnsMulSub_pow2_step env ha.1 hb.1 hc.1 hpr), hp, hf⟩

theorem rnsMulSub_complete (env : ProverEnvironment K) {a b c : RnsVal} {va vb vc : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb)
    (hc : RnsRepresents env.toEnvironment c vc) :
    completeJudge env (rnsMulSub a b c) (fun v => RnsRepresents env.toEnvironment v (va * vb - vc)) :=
  completeJudge.bind (xorMulPow2Rows_complete env a.p2 b.p2) fun _ ⟨_, hpr⟩ =>
  completeJudge.bind (evalPow2RowsCin_complete env pow2W_pos (1 : Wire) _ 0) fun _ hp2 =>
  completeJudge.bind (pairMulSub_complete env pairWs_pos ha.2.1 hb.2.1 hc.2.1) fun _ hp =>
  completeJudge.bind (fermMulSub_complete env fermWs_pos ha.2.2 hb.2.2 hc.2.2) fun _ hf =>
  completeJudge.pure _ ⟨hp2.trans (rnsMulSub_pow2_step env.toEnvironment ha.1 hb.1 hc.1 hpr), hp, hf⟩

/-! ## 7. Unified RNS Zero-Check (`rnsAssertQuadLinZero`)

Checks `quad + Σ pos - Σ neg - qConst * k + cBias ≡ 0 (mod rnsLcm)` where `quad` is:
- `RnsQuad.none` (`0`),
- `RnsQuad.mul a b` (`a * b`), or
- `RnsQuad.sqr a` (`a^2`).
-/

inductive RnsQuadKind
  | empty
  | mul
  | sqr

inductive RnsQuad
  | empty
  | mul (a b : RnsVal)
  | sqr (a : RnsVal)

def RnsQuad.kind : RnsQuad → RnsQuadKind
  | .empty => .empty
  | .mul _ _ => .mul
  | .sqr _ => .sqr

def RnsQuadAffine : RnsQuad → Prop
  | .empty => True
  | .mul a b => RnsAffine a ∧ RnsAffine b
  | .sqr a => RnsAffine a

def RnsQuadReads (n : ℕ) : RnsQuad → Prop
  | .empty => True
  | .mul a b => RnsReads n a ∧ RnsReads n b
  | .sqr a => RnsReads n a

def RnsQuadRepresents (env : Environment K) : RnsQuad → ℤ → Prop
  | .empty, v => v = 0
  | .mul a b, v => ∃ va vb, RnsRepresents env a va ∧ RnsRepresents env b vb ∧ v = va * vb
  | .sqr a, v => ∃ va, RnsRepresents env a va ∧ v = va * va

/-- Single-modulus quadratic row generator for `pow2`, `mers`, and `ferm`. -/
def quadPow2Rows (q : RnsQuad) : Circuit K (List (Word pow2W)) :=
  match q with
  | .empty => pure []
  | .mul a b => xorMulPow2Rows a.p2 b.p2
  | .sqr a => xorSqrPow2Rows a.p2

def quadPow2RowCount : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => xorMulPow2RowCount pow2W
  | .sqr => xorSqrPow2RowCount pow2W

def quadPow2Ands : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => xorMulPow2Cost pow2W
  | .sqr => xorSqrPow2Cost pow2W

theorem quadPow2Rows_output_len (q : RnsQuad) (n : ℕ) :
    ((quadPow2Rows q).output n).length = quadPow2RowCount q.kind := by
  cases q with
  | empty => rfl
  | mul a b => exact xorMulPow2Rows_output_len a.p2 b.p2 n
  | sqr a => exact xorSqrPow2Rows_output_len a.p2 n

theorem quadPow2Rows_cost (q : RnsQuad) :
    CostIs (quadPow2Rows q) ⟨quadPow2Ands q.kind, quadPow2Ands q.kind⟩ := by
  cases q with
  | empty => exact costIs_eq (CostIs.pure _) rfl
  | mul a b => exact xorMulPow2Rows_cost a.p2 b.p2
  | sqr a => exact xorSqrPow2Rows_cost a.p2

theorem quadPow2Rows_elab (q : RnsQuad) :
    ElabSpec (quadPow2Rows q) (quadPow2Ands q.kind) := by
  cases q with
  | empty => exact ElabSpec.pure _
  | mul a b => exact xorMulPow2Rows_elab a.p2 b.p2
  | sqr a => exact xorSqrPow2Rows_elab a.p2

theorem quadPow2Rows_checked {aff : Prop} {q : RnsQuad} (hq : aff → RnsQuadAffine q) :
    Checked aff (quadPow2Rows q) (fun rs => ∀ x ∈ rs, GF2Core.AffineW x) := by
  cases q with
  | empty => exact Checked.pure _ fun _ _ hx => by cases hx
  | mul a b => exact Checked.weaken (xorMulPow2Rows_checked a.p2 b.p2 (fun h => (hq h).1.1) (fun h => (hq h).2.1)) (fun _ h => h.2)
  | sqr a => exact Checked.weaken (xorSqrPow2Rows_checked a.p2 (fun h => (hq h).1)) (fun _ h => h.2)

theorem quadPow2Rows_safe {n : ℕ} {q : RnsQuad} (hq : RnsQuadReads n q) :
    Safe n (quadPow2Rows q) (fun m rs => ∀ x ∈ rs, ReadsW m x) := by
  cases q with
  | empty => exact Safe.pure _ fun _ _ _ hx => by cases hx
  | mul a b => exact Safe.weaken (xorMulPow2Rows_safe a.p2 b.p2 hq.1.1 hq.2.1) (fun _ _ h => h.2)
  | sqr a => exact Safe.weaken (xorSqrPow2Rows_safe a.p2 hq.1) (fun _ _ h => h.2)

theorem quadPow2Rows_sound (env : Environment K) {q : RnsQuad} {vq : ℤ}
    (hq : RnsQuadRepresents env q vq) :
    soundJudge env (quadPow2Rows q) (fun rs =>
      listWordSum env rs ≡ vq [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  cases q with
  | empty => subst hq; exact soundJudge.pure _ (by simp [listWordSum])
  | mul a b =>
    rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact soundJudge.weaken (xorMulPow2Rows_sound env a.p2 b.p2) fun _ ⟨_, h⟩ => h.trans (ha.1.mul hb.1)
  | sqr a =>
    rcases hq with ⟨va, ha, rfl⟩
    exact soundJudge.weaken (xorSqrPow2Rows_sound env a.p2) fun _ ⟨_, h⟩ => h.trans (ha.1.mul ha.1)

theorem quadPow2Rows_complete (env : ProverEnvironment K) {q : RnsQuad} {vq : ℤ}
    (hq : RnsQuadRepresents env.toEnvironment q vq) :
    completeJudge env (quadPow2Rows q) (fun rs =>
      listWordSum env.toEnvironment rs ≡ vq [ZMOD (modVal .pow2 pow2W : ℤ)]) := by
  cases q with
  | empty => subst hq; exact completeJudge.pure _ (by simp [listWordSum])
  | mul a b =>
    rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact completeJudge.weaken (xorMulPow2Rows_complete env a.p2 b.p2) fun _ ⟨_, h⟩ => h.trans (ha.1.mul hb.1)
  | sqr a =>
    rcases hq with ⟨va, ha, rfl⟩
    exact completeJudge.weaken (xorSqrPow2Rows_complete env a.p2) fun _ ⟨_, h⟩ => h.trans (ha.1.mul ha.1)

/-- Single-word linear row sum helpers for `pow2`, `mers`, and `ferm`. -/
theorem listWordSum_map_notWord_pow2 (env : Environment K) {w : ℕ}
    (xs : List (Word w)) (vs : List ℤ)
    (hrep : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .pow2 w : ℤ)]) xs vs) :
    listWordSum env (xs.map notWord) ≡ -vs.sum - (xs.length : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
  induction hrep with
  | nil => simp [listWordSum]
  | cons h _ ih =>
    simp only [List.map_cons, listWordSum, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := ((wordVal_notWord_pow2 env _).trans (h.neg.add_right (-1))).add ih
    convert h1 using 1; ring

theorem listWordSum_map_notWord_mers (env : Environment K) {w : ℕ}
    (xs : List (Word w)) (vs : List ℤ)
    (hrep : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) xs vs) :
    listWordSum env (xs.map notWord) ≡ -vs.sum [ZMOD (modVal .mers w : ℤ)] := by
  induction hrep with
  | nil => simp [listWordSum]
  | cons h _ ih =>
    simp only [List.map_cons, listWordSum, List.sum_cons]
    have h1 := ((wordVal_notWord_mers env _).trans h.neg).add ih
    convert h1 using 1; ring

theorem listWordSum_pos_mod (k : ModKind) (env : Environment K) {w : ℕ}
    (xs : List (Word w)) (vs : List ℤ)
    (hrep : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal k w : ℤ)]) xs vs) :
    listWordSum env xs ≡ vs.sum [ZMOD (modVal k w : ℤ)] := by
  induction hrep with
  | nil => simp [listWordSum]
  | cons h _ ih =>
    simp only [listWordSum, List.sum_cons]
    exact h.add ih

theorem listWordSum_flatMap_fermPos (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (xs : List (Word (w + 1))) (vs : List ℤ)
    (hrep : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) xs vs) :
    listWordSum env (xs.flatMap fermPosRows) ≡ vs.sum + (xs.length : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  induction hrep with
  | nil => simp [listWordSum]
  | cons h _ ih =>
    simp only [List.flatMap_cons, listWordSum_append, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := ((listWordSum_fermPosRows env hw _).trans (h.add_right 1)).add ih
    convert h1 using 1; ring

theorem listWordSum_flatMap_fermNeg (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (xs : List (Word (w + 1))) (vs : List ℤ)
    (hrep : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) xs vs) :
    listWordSum env (xs.flatMap fermNegRows) ≡ -vs.sum - 2 * (xs.length : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  induction hrep with
  | nil => simp [listWordSum]
  | cons h _ ih =>
    simp only [List.flatMap_cons, listWordSum_append, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := ((listWordSum_fermNegRows env hw _).trans (h.neg.add_right (-2))).add ih
    convert h1 using 1; ring

theorem length_flatMap_fermPos {w : ℕ} (xs : List (Word (w + 1))) :
    (xs.flatMap fermPosRows).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [fermPosRows, ih]; omega

theorem length_flatMap_fermNeg {w : ℕ} (xs : List (Word (w + 1))) :
    (xs.flatMap fermNegRows).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [fermNegRows, ih]; omega

/-- Single-modulus Mersenne quadratic+linear zero check. -/
def assertMersQuadLinZero {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w)))
    (pos neg : List (Word w)) (k : Word w) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← match q with
    | none => pure []
    | some (a, some b) => mulMersRowsOpt a b
    | some (a, none) => xorSqrMersRows hw a
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  let rows := qrows ++ pos ++ neg.map notWord
  assertScaled hw (negModConst .mers w qConst) k rows (qBias - cBias)


def packTwoBitsWord (w : ℕ) (b0 b1 : Wire) : Circuit K (Word w) :=
  andGate b0 b1 >>= fun c =>
  pure (Vector.ofFn fun i : Fin w =>
    if i.val = 0 then b0 + b1
    else if i.val = 1 then c
    else (0 : Wire))

def packThreeBitsWord (w : ℕ) (b0 b1 b2 : Wire) : Circuit K (Word w) :=
  andGate (b0 + b1) (b0 + b2) >>= fun a =>
  pure (Vector.ofFn fun i : Fin w =>
    if i.val = 0 then b0 + b1 + b2
    else if i.val = 1 then b0 + a
    else (0 : Wire))

private theorem wordVal_twoBits (env : Environment K) {w : ℕ} (hw : 2 ≤ w) (x0 x1 : Wire) :
    wordVal env (Vector.ofFn fun i : Fin w =>
      if i.val = 0 then x0 else if i.val = 1 then x1 else (0 : Wire)) =
      (x0.eval env).val + 2 * (x1.eval env).val := by
  rw [wordVal_eq_sum]
  have hw2 : w = 2 + (w - 2) := by omega
  conv_lhs => arg 1; rw [hw2]
  rw [Finset.sum_range_add]
  have s1 : (∑ j ∈ Finset.range 2, (((Vector.ofFn fun i : Fin w =>
      if i.val = 0 then x0 else if i.val = 1 then x1 else (0 : Wire))[j]?.getD 0).eval env).val * 2 ^ j) =
      (x0.eval env).val + 2 * (x1.eval env).val := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0w : 0 < w := by omega
    have h1w : 1 < w := by omega
    simp [h0w, h1w]; ring
  have h0_eval : ZMod.val (Expression.eval env (0 : Wire)) = 0 := rfl
  have s2 : (∑ j ∈ Finset.range (w - 2), (((Vector.ofFn fun i : Fin w =>
      if i.val = 0 then x0 else if i.val = 1 then x1 else (0 : Wire))[2 + j]?.getD 0).eval env).val * 2 ^ (2 + j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjw : 2 + j < w := by have := Finset.mem_range.mp hj; omega
    have hne0 : 2 + j ≠ 0 := by omega
    have hne1 : 2 + j ≠ 1 := by omega
    simp [hjw, hne0, hne1, h0_eval]
  rw [s1, s2, add_zero]

private theorem zmod2_add_two_mul_and (a b : K) :
    (a + b).val + 2 * (a * b).val = a.val + b.val := by
  fin_cases a <;> fin_cases b <;> decide

private theorem zmod2_full_adder (a b c : K) :
    (a + b + c).val + 2 * (a + (a + b) * (a + c)).val = a.val + b.val + c.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

def packFermTopBits (w : ℕ) : List Wire → Circuit K (List (Word w))
  | [] => pure []
  | [b] => pure [bit0Word w b]
  | [b0, b1] => packTwoBitsWord w b0 b1 >>= fun r => pure [r]
  | b0 :: b1 :: b2 :: rest =>
      packThreeBitsWord w b0 b1 b2 >>= fun r =>
      packFermTopBits w rest >>= fun rs =>
      pure (r :: rs)

def packFermTopBitsLen (k : ℕ) : ℕ := (k + 2) / 3

def packFermTopBitsAnds (k : ℕ) : ℕ := k / 3 + if k % 3 = 2 then 1 else 0

theorem packFermTopBits_len (w : ℕ) : ∀ (bits : List Wire) (n : ℕ),
    ((packFermTopBits w bits).output n).length = packFermTopBitsLen bits.length
  | [], _ => rfl
  | [_], _ => by simp [packFermTopBits, Circuit.pure_output_eq, packFermTopBitsLen]
  | [b0, b1], n => by
      simp only [packFermTopBits, packTwoBitsWord, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_singleton, packFermTopBitsLen]; simp
  | b0 :: b1 :: b2 :: rest, n => by
      simp only [packFermTopBits, packThreeBitsWord, Circuit.bind_output_eq, Circuit.pure_output_eq, List.length_cons]
      rw [packFermTopBits_len w rest]
      simp [packFermTopBitsLen]; omega

theorem packFermTopBits_cost (w : ℕ) : ∀ (bits : List Wire),
    CostIs (packFermTopBits w bits) ⟨packFermTopBitsAnds bits.length, packFermTopBitsAnds bits.length⟩
  | [] => costIs_eq (CostIs.pure _) (by simp [packFermTopBitsAnds, Count.zero])
  | [b] => costIs_eq (CostIs.pure _) (by simp [packFermTopBitsAnds, Count.zero])
  | [b0, b1] => costIs_eq
      (CostIs.bind (andGate_cost b0 b1) fun _ => CostIs.pure _)
      (by simp [packFermTopBitsAnds, Count.zero]; rfl)
  | b0 :: b1 :: b2 :: rest => costIs_eq
      (CostIs.bind (andGate_cost (b0 + b1) (b0 + b2)) fun _ =>
       CostIs.bind (packFermTopBits_cost w rest) fun _ => CostIs.pure _)
      (by
        have hadd : ∀ x y : Count, x + y = ⟨x.allocations + y.allocations, x.constraints + y.constraints⟩ :=
          fun _ _ => rfl
        have hdiv : (rest.length + 1 + 1 + 1) / 3 = rest.length / 3 + 1 := by omega
        have hmod : (rest.length + 1 + 1 + 1) % 3 = rest.length % 3 := by omega
        simp only [packFermTopBitsAnds, List.length_cons, Count.zero, hadd, hdiv, hmod]
        congr 1 <;> omega)

theorem packFermTopBits_elab (w : ℕ) : ∀ (bits : List Wire),
    ElabSpec (packFermTopBits w bits) (packFermTopBitsAnds bits.length)
  | [] => ElabSpec.eq (ElabSpec.pure _) (by simp [packFermTopBitsAnds])
  | [b] => ElabSpec.eq (ElabSpec.pure _) (by simp [packFermTopBitsAnds])
  | [b0, b1] => by
      unfold packFermTopBits packTwoBitsWord
      exact ElabSpec.eq
        (ElabSpec.bind (ElabSpec.bind (andGate_elab b0 b1) fun _ => ElabSpec.pure _) fun _ => ElabSpec.pure _)
        (by simp [packFermTopBitsAnds])
  | b0 :: b1 :: b2 :: rest => by
      unfold packFermTopBits packThreeBitsWord
      exact ElabSpec.eq
        (ElabSpec.bind (ElabSpec.bind (andGate_elab (b0 + b1) (b0 + b2)) fun _ => ElabSpec.pure _) fun _ =>
         ElabSpec.bind (packFermTopBits_elab w rest) fun _ => ElabSpec.pure _)
        (by
          have hdiv : (rest.length + 1 + 1 + 1) / 3 = rest.length / 3 + 1 := by omega
          have hmod : (rest.length + 1 + 1 + 1) % 3 = rest.length % 3 := by omega
          simp only [packFermTopBitsAnds, List.length_cons, hdiv, hmod]; omega)

theorem packFermTopBits_checked {aff : Prop} (w : ℕ) : ∀ (bits : List Wire),
    (aff → ∀ b ∈ bits, Affine b) →
    Checked aff (packFermTopBits w bits) (fun rs => rs.length = packFermTopBitsLen bits.length ∧ ∀ x ∈ rs, GF2Core.AffineW x)
  | [], _ => Checked.pure _ fun _ => ⟨rfl, fun _ hx => by cases hx⟩
  | [b], hb => Checked.pure _ fun h => ⟨by simp [packFermTopBitsLen], fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact affine_bitScaleWord w (hb h b (by simp)) 1⟩
  | [b0, b1], hb => by
      unfold packFermTopBits packTwoBitsWord
      refine Checked.bind (Checked.bind (andGate_checked b0 b1 (fun h => hb h b0 (by simp)) (fun h => hb h b1 (by simp))) fun c hc =>
        (show Checked aff (pure _) GF2Core.AffineW from Checked.pure _ fun h i hi => by
          simp only [Vector.getElem_ofFn]; split_ifs
          · exact affine_add (hb h b0 (by simp)) (hb h b1 (by simp))
          · exact hc h
          · exact affine_const 0)) fun r hr =>
        Checked.pure _ fun h => ⟨by simp [packFermTopBitsLen], fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hr h⟩
  | b0 :: b1 :: b2 :: rest, hb => by
      unfold packFermTopBits packThreeBitsWord
      refine Checked.bind (Checked.bind (andGate_checked (b0 + b1) (b0 + b2)
          (fun h => affine_add (hb h b0 (by simp)) (hb h b1 (by simp)))
          (fun h => affine_add (hb h b0 (by simp)) (hb h b2 (by simp)))) fun a ha =>
        (show Checked aff (pure _) GF2Core.AffineW from Checked.pure _ fun h i hi => by
          simp only [Vector.getElem_ofFn]; split_ifs
          · exact affine_add (affine_add (hb h b0 (by simp)) (hb h b1 (by simp))) (hb h b2 (by simp))
          · exact affine_add (hb h b0 (by simp)) (ha h)
          · exact affine_const 0)) fun r hr =>
        Checked.bind (packFermTopBits_checked w rest (fun h b hmem => hb h b (by simp [hmem]))) fun rs hrs =>
        Checked.pure _ fun h => ⟨by simp [(hrs h).1, packFermTopBitsLen]; omega, fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hr h
          · exact (hrs h).2 x hx⟩

theorem packFermTopBits_safe (w : ℕ) : ∀ {n : ℕ} (bits : List Wire),
    (∀ b ∈ bits, Reads n b) →
    Safe n (packFermTopBits w bits) (fun m rs => rs.length = packFermTopBitsLen bits.length ∧ ∀ x ∈ rs, ReadsW m x)
  | n, [], _ => Safe.pure _ fun _ _ => ⟨rfl, fun _ hx => by cases hx⟩
  | n, [b], hb => Safe.pure _ fun _ hn => ⟨by simp [packFermTopBitsLen], fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx
      exact (reads_bitScaleWord w (hb b (by simp)) 1).mono hn⟩
  | n, [b0, b1], hb => by
      unfold packFermTopBits packTwoBitsWord
      refine Safe.bind (Safe.bind (andGate_safe b0 b1 (hb b0 (by simp)) (hb b1 (by simp))) fun _ hk c hc =>
        (show Safe _ (pure _) (fun m (x : Word w) => ReadsW m x) from Safe.pure _ fun _ hn i hi => by
          simp only [Vector.getElem_ofFn]; split_ifs
          · exact (Reads.add (hb b0 (by simp)) (hb b1 (by simp))).mono (hk.trans hn)
          · exact hc.mono hn
          · exact Reads.const _ 0)) fun _ _ r hr =>
        Safe.pure _ fun _ hn => ⟨by simp [packFermTopBitsLen], fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hr.mono hn⟩
  | n, b0 :: b1 :: b2 :: rest, hb => by
      unfold packFermTopBits packThreeBitsWord
      refine Safe.bind (Safe.bind (andGate_safe (b0 + b1) (b0 + b2)
          (Reads.add (hb b0 (by simp)) (hb b1 (by simp)))
          (Reads.add (hb b0 (by simp)) (hb b2 (by simp)))) fun _ hk1 a ha =>
        (show Safe _ (pure _) (fun m (x : Word w) => ReadsW m x) from Safe.pure _ fun _ hn i hi => by
          simp only [Vector.getElem_ofFn]; split_ifs
          · exact (Reads.add (Reads.add (hb b0 (by simp)) (hb b1 (by simp))) (hb b2 (by simp))).mono (hk1.trans hn)
          · exact (Reads.add ((hb b0 (by simp)).mono hk1) ha).mono hn
          · exact Reads.const _ 0)) fun _ hk1 r hr =>
        Safe.bind (packFermTopBits_safe w rest (fun b hmem => (hb b (by simp [hmem])).mono hk1)) fun _ hk2 rs hrs =>
        Safe.pure _ fun _ hn => ⟨by simp [hrs.1, packFermTopBitsLen]; omega, fun x hx => by
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hr.mono (hk2.trans hn)
          · exact (hrs.2 x hx).mono hn⟩

private def wireListVal (env : Environment K) (bits : List Wire) : ℕ :=
  (bits.map fun b => (b.eval env).val).sum

theorem packFermTopBits_sound (env : Environment K) {w : ℕ} (hw : 2 ≤ w) : ∀ (bits : List Wire),
    soundJudge env (packFermTopBits w bits) (fun rs =>
      rs.length = packFermTopBitsLen bits.length ∧ listWordSum env rs = wireListVal env bits)
  | [] => soundJudge.pure _ ⟨rfl, by simp [listWordSum, wireListVal]⟩
  | [b] => soundJudge.pure _ ⟨by simp [packFermTopBitsLen], by
      have hw1 : 1 ≤ w := by omega
      simp only [listWordSum, wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact_mod_cast wordVal_bit0Word env hw1 b⟩
  | [b0, b1] => by
      unfold packFermTopBits packTwoBitsWord
      refine soundJudge.bind (soundJudge.bind (andGate_sound env b0 b1) fun c hc =>
        (show soundJudge env (pure _) (fun r : Word w => wordVal env r = (b0.eval env).val + (b1.eval env).val) from soundJudge.pure _ (by
          rw [wordVal_twoBits env hw]; simp only [Expression.eval, hc]
          exact zmod2_add_two_mul_and (b0.eval env) (b1.eval env)))) fun r hr =>
        soundJudge.pure _ ⟨by simp [packFermTopBitsLen], by
          simp only [listWordSum, wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact_mod_cast hr⟩
  | b0 :: b1 :: b2 :: rest => by
      unfold packFermTopBits packThreeBitsWord
      refine soundJudge.bind (soundJudge.bind (andGate_sound env (b0 + b1) (b0 + b2)) fun a ha =>
        (show soundJudge env (pure _) (fun r : Word w => wordVal env r = (b0.eval env).val + (b1.eval env).val + (b2.eval env).val) from soundJudge.pure _ (by
          rw [wordVal_twoBits env hw]; simp only [Expression.eval, ha]
          exact zmod2_full_adder (b0.eval env) (b1.eval env) (b2.eval env)))) fun r hr =>
        soundJudge.bind (packFermTopBits_sound env hw rest) fun rs ⟨hlen, hrs⟩ =>
        soundJudge.pure _ ⟨by simp [hlen, packFermTopBitsLen]; omega, by
          simp only [listWordSum, wireListVal, List.map_cons, List.sum_cons] at hrs ⊢
          rw [hrs]; zify at hr; rw [hr]; push_cast; omega⟩

theorem packFermTopBits_complete (env : ProverEnvironment K) {w : ℕ} (hw : 2 ≤ w) : ∀ (bits : List Wire),
    completeJudge env (packFermTopBits w bits) (fun rs =>
      rs.length = packFermTopBitsLen bits.length ∧ listWordSum env.toEnvironment rs = wireListVal env.toEnvironment bits)
  | [] => completeJudge.pure _ ⟨rfl, by simp [listWordSum, wireListVal]⟩
  | [b] => completeJudge.pure _ ⟨by simp [packFermTopBitsLen], by
      have hw1 : 1 ≤ w := by omega
      simp only [listWordSum, wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact_mod_cast wordVal_bit0Word env.toEnvironment hw1 b⟩
  | [b0, b1] => by
      unfold packFermTopBits packTwoBitsWord
      refine completeJudge.bind (completeJudge.bind (andGate_complete env b0 b1) fun c hc =>
        (show completeJudge env (pure _) (fun r : Word w => wordVal env.toEnvironment r = (b0.eval env.toEnvironment).val + (b1.eval env.toEnvironment).val) from completeJudge.pure _ (by
          rw [wordVal_twoBits env.toEnvironment hw]; simp only [Expression.eval, hc]
          exact zmod2_add_two_mul_and (b0.eval env.toEnvironment) (b1.eval env.toEnvironment)))) fun r hr =>
        completeJudge.pure _ ⟨by simp [packFermTopBitsLen], by
          simp only [listWordSum, wireListVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact_mod_cast hr⟩
  | b0 :: b1 :: b2 :: rest => by
      unfold packFermTopBits packThreeBitsWord
      refine completeJudge.bind (completeJudge.bind (andGate_complete env (b0 + b1) (b0 + b2)) fun a ha =>
        (show completeJudge env (pure _) (fun r : Word w => wordVal env.toEnvironment r = (b0.eval env.toEnvironment).val + (b1.eval env.toEnvironment).val + (b2.eval env.toEnvironment).val) from completeJudge.pure _ (by
          rw [wordVal_twoBits env.toEnvironment hw]; simp only [Expression.eval, ha]
          exact zmod2_full_adder (b0.eval env.toEnvironment) (b1.eval env.toEnvironment) (b2.eval env.toEnvironment)))) fun r hr =>
        completeJudge.bind (packFermTopBits_complete env hw rest) fun rs ⟨hlen, hrs⟩ =>
        completeJudge.pure _ ⟨by simp [hlen, packFermTopBitsLen]; omega, by
          simp only [listWordSum, wireListVal, List.map_cons, List.sum_cons] at hrs ⊢
          rw [hrs]; zify at hr; rw [hr]; push_cast; omega⟩

private theorem listWordSum_fermPos_split (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (pos : List (Word (w + 1))) (vpos : List ℤ)
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos) :
    (listWordSum env (pos.map vpop) : ℤ) + (wireListVal env (pos.map fun x => (1 : Wire) + x[w]) : ℤ) ≡
      vpos.sum + (pos.length : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have h1 := listWordSum_flatMap_fermPos env hw pos vpos hp
  have hsum : listWordSum env (pos.flatMap fermPosRows) =
      listWordSum env (pos.map vpop) + wireListVal env (pos.map fun x => (1 : Wire) + x[w]) := by
    clear h1 hp vpos
    induction pos with
    | nil => simp [listWordSum, wireListVal]
    | cons x xs ih =>
        simp only [List.flatMap_cons, fermPosRows, listWordSum_append, listWordSum, List.map_cons,
          wireListVal, List.sum_cons, add_zero] at ih ⊢
        rw [wordVal_bit0Word env hw, ih]; omega
  have hsumZ : (listWordSum env (pos.flatMap fermPosRows) : ℤ) = (listWordSum env (pos.map vpop) : ℤ) + (wireListVal env (pos.map fun x => (1 : Wire) + x[w]) : ℤ) := by exact_mod_cast hsum
  rw [← hsumZ]; exact h1

private theorem listWordSum_fermNeg_split (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (neg : List (Word (w + 1))) (vneg : List ℤ)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg) :
    (listWordSum env (neg.map fun y => notWord (vpop y)) : ℤ) + (wireListVal env (neg.map fun y => y[w]) : ℤ) ≡
      -vneg.sum - 2 * (neg.length : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have h1 := listWordSum_flatMap_fermNeg env hw neg vneg hn
  have hsum : listWordSum env (neg.flatMap fermNegRows) =
      listWordSum env (neg.map fun y => notWord (vpop y)) + wireListVal env (neg.map fun y => y[w]) := by
    clear h1 hn vneg
    induction neg with
    | nil => simp [listWordSum, wireListVal]
    | cons y ys ih =>
        simp only [List.flatMap_cons, fermNegRows, listWordSum_append, listWordSum, List.map_cons,
          wireListVal, List.sum_cons, add_zero] at ih ⊢
        rw [wordVal_bit0Word env hw, ih]; omega
  have hsumZ : (listWordSum env (neg.flatMap fermNegRows) : ℤ) = (listWordSum env (neg.map fun y => notWord (vpop y)) : ℤ) + (wireListVal env (neg.map fun y => y[w]) : ℤ) := by exact_mod_cast hsum
  rw [← hsumZ]; exact h1

def fermTopRows (w : ℕ) (bits : List Wire) : Circuit K (List (Word w)) :=
  if _h2 : 2 ≤ w then packFermTopBits w bits else pure (bits.map (bit0Word w))

/-- Fold 1 top bit via `cin` or 2 top bits via `assertTargetFermPair2Bits`. -/
def assertZeroModRowsFermTop {w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ) : Circuit K Unit :=
  match topBits with
  | [] => assertZeroModRows .ferm hw baseRows bias
  | [b0] => assertZeroModRowsFerm1Bit baseRows b0 bias
  | b0 :: b1 :: rest => do
      let topRows ← fermTopRows w rest
      assertZeroModRowsFerm2Bits hw (baseRows ++ topRows) b0 b1 bias

def assertZeroModRowsFermTopCost (w baseLen nTop : ℕ) (bias : ℤ) : Count :=
  match nTop with
  | 0 => assertZeroModRowsCost .ferm w baseLen bias
  | 1 => assertZeroModRowsCost .ferm w baseLen bias
  | n + 2 =>
      let topLen := if 2 ≤ w then packFermTopBitsLen n else n
      let topAnds := if 2 ≤ w then packFermTopBitsAnds n else 0
      ⟨topAnds, topAnds⟩ + assertZeroModRowsFerm2BitsCost w (baseLen + topLen) bias

def assertZeroModRowsFermTopElab (w baseLen nTop : ℕ) : ℕ :=
  match nTop with
  | 0 => assertZeroModRowsElab .ferm w baseLen 0
  | 1 => assertZeroModRowsElab .ferm w baseLen 0
  | n + 2 =>
      let topLen := if 2 ≤ w then packFermTopBitsLen n else n
      let topAnds := if 2 ≤ w then packFermTopBitsAnds n else 0
      topAnds + assertZeroModRowsFerm2BitsElab w (baseLen + topLen)

/-- Combine the linear check and the quotient. Unsupported widths and
    coefficients retain the direct signed-rotation path. -/
def assertScaledF {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) : Circuit K Unit :=
  if SplitFerm.good w c then do
    let z ← SplitFerm.raw (SplitFerm.first c k)
    assertZeroModRowsFermTop hw (rs ++ SplitFerm.remaining c k z) bits (bias + SplitFerm.correction w c)
  else assertZeroModRowsFermTop hw (rs ++ nafFermRows c k) bits bias

def assertScaledFCost (w c n t : ℕ) (bias : ℤ) : Count :=
  if SplitFerm.good w c then
    let g := SplitFerm.rawCount w (SplitFerm.size w c)
    ⟨g,g⟩ + assertZeroModRowsFermTopCost w (n + SplitFerm.length w c) t (bias + SplitFerm.correction w c)
  else assertZeroModRowsFermTopCost w (n + nafFermRowCount w c) t bias

def assertScaledFElab (w c n t : ℕ) : ℕ :=
  if SplitFerm.good w c then
    SplitFerm.rawCount w (SplitFerm.size w c) +
      assertZeroModRowsFermTopElab w (n + SplitFerm.length w c) t
  else assertZeroModRowsFermTopElab w (n + nafFermRowCount w c) t

/-- Single-modulus Fermat quadratic+linear zero check (folding 1 or 2 top bits directly). -/
def separateFermQuadLinZero {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  let qrows ← match q with
    | none => pure []
    | some (a, some b) => signedMulFermRows a b
    | some (a, none) => signedSqrFermRows hw a
  let qBias : ℤ := match q with
    | none => 0
    | some (_, some _) => signedMulFermBias w
    | some (_, none) => signedSqrFermBias w
  let qNeg := negModConst .ferm w qConst
  let baseRows := qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y))
  let bias := qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w qNeg - cBias
  assertScaledF hw qNeg k baseRows topBits bias

def quadMersRowCount (w : ℕ) : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => mulMersRowCountOpt w
  | .sqr => xorSqrMersRowCount w

def quadMersAnds (w : ℕ) : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => mulMersAndsOpt w
  | .sqr => 0

def quadFermRowCount (w : ℕ) : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => signedMulFermRowCount w
  | .sqr => signedSqrFermRowCount w

def quadFermAnds (w : ℕ) : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => signedMulFermAnds w
  | .sqr => 2

def quadFermBias (w : ℕ) : RnsQuadKind → ℤ
  | .empty => 0
  | .mul => signedMulFermBias w
  | .sqr => signedSqrFermBias w

def quadMersBias (w : ℕ) : RnsQuadKind → ℤ
  | .empty => 0
  | .mul => -mulMersBiasOpt w
  | .sqr => 0

def mersQuadKind {w : ℕ} : Option (Word w × Option (Word w)) → RnsQuadKind
  | none => .empty
  | some (_, some _) => .mul
  | some (_, none) => .sqr

def assertMersQuadLinZeroCost (w : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : Count :=
  let nRows := quadMersRowCount w qk + nPos + nNeg
  ⟨quadMersAnds w qk, quadMersAnds w qk⟩ + assertScaledCost w (negModConst .mers w qConst) nRows (quadMersBias w qk - cBias)

def assertMersQuadLinZeroElab (w : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : ℕ :=
  let nRows := quadMersRowCount w qk + nPos + nNeg
  quadMersAnds w qk + assertScaledElab w (negModConst .mers w qConst) nRows (quadMersBias w qk - cBias)

def separateFermQuadLinZeroCost (w : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .ferm w qConst
  let baseLen := quadFermRowCount w qk + nPos + nNeg
  let bias := quadFermBias w qk + (nPos : ℤ) - 2 * (nNeg : ℤ) + nafFermBias w qNeg - cBias
  ⟨quadFermAnds w qk, quadFermAnds w qk⟩ + assertScaledFCost w qNeg baseLen (nPos + nNeg) bias

def separateFermQuadLinZeroElab (w : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (_cBias : ℤ) : ℕ :=
  let qNeg := negModConst .ferm w qConst
  let baseLen := quadFermRowCount w qk + nPos + nNeg
  quadFermAnds w qk + assertScaledFElab w qNeg baseLen (nPos + nNeg)

theorem assertMersQuadLinZero_cost {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (pos neg : List (Word w)) (k : Word w) (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertMersQuadLinZero hw q pos neg k qConst cBias)
      (assertMersQuadLinZeroCost w (mersQuadKind q) pos.length neg.length qConst cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · refine costIs_eq (costIs_bind_pred (CostIs.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql =>
      costIs_eq (c₂ := assertScaledCost w (negModConst .mers w qConst) (0 + pos.length + neg.length) (0 - cBias)) (assertScaled_cost hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinZeroCost, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias, nafMersRows_len,
      Count.zero, count_zero_add, count_add_assoc]
  · refine costIs_eq (costIs_bind_pred (xorSqrMersRows_cost hw a) (xorSqrMersRows_output_len hw a) fun qrows hql =>
      costIs_eq (c₂ := assertScaledCost w (negModConst .mers w qConst) (xorSqrMersRowCount w + pos.length + neg.length) (0 - cBias)) (assertScaled_cost hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinZeroCost, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]
  · refine costIs_eq (costIs_bind_pred (mulMersRowsOpt_cost a b) (mulMersRowsOpt_output_len a b) fun qrows hql =>
      costIs_eq (c₂ := assertScaledCost w (negModConst .mers w qConst) (mulMersRowCountOpt w + pos.length + neg.length) (-mulMersBiasOpt w - cBias)) (assertScaled_cost hw (negModConst .mers w qConst) k _ (-mulMersBiasOpt w - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinZeroCost, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]

theorem assertMersQuadLinZero_elab {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (pos neg : List (Word w)) (k : Word w) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertMersQuadLinZero hw q pos neg k qConst cBias)
      (assertMersQuadLinZeroElab w (mersQuadKind q) pos.length neg.length qConst cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · refine ElabSpec.eq (elabSpec_bind_pred (ElabSpec.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql =>
      ElabSpec.eq (l₂ := assertScaledElab w (negModConst .mers w qConst) (0 + pos.length + neg.length) (0 - cBias)) (assertScaled_elab hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinZeroElab, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias, nafMersRows_len, add_assoc]
  · refine ElabSpec.eq (elabSpec_bind_pred (xorSqrMersRows_elab hw a) (xorSqrMersRows_output_len hw a) fun qrows hql =>
      ElabSpec.eq (l₂ := assertScaledElab w (negModConst .mers w qConst) (xorSqrMersRowCount w + pos.length + neg.length) (0 - cBias)) (assertScaled_elab hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinZeroElab, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]
  · refine ElabSpec.eq (elabSpec_bind_pred (mulMersRowsOpt_elab a b) (mulMersRowsOpt_output_len a b) fun qrows hql =>
      ElabSpec.eq (l₂ := assertScaledElab w (negModConst .mers w qConst) (mulMersRowCountOpt w + pos.length + neg.length) (-mulMersBiasOpt w - cBias)) (assertScaled_elab hw (negModConst .mers w qConst) k _ (-mulMersBiasOpt w - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinZeroElab, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]

private theorem topRows_cost (w : ℕ) (bits : List Wire) :
    CostIs (fermTopRows w bits)
      ⟨if 2 ≤ w then packFermTopBitsAnds bits.length else 0,
       if 2 ≤ w then packFermTopBitsAnds bits.length else 0⟩ := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2, if_pos h2]; exact packFermTopBits_cost w bits
  · simp only [dif_neg h2, if_neg h2]; exact costIs_eq (CostIs.pure _) (by simp [Count.zero])

private theorem topRows_output_len (w : ℕ) (bits : List Wire) (n : ℕ) :
    ((fermTopRows w bits).output n).length =
      if 2 ≤ w then packFermTopBitsLen bits.length else bits.length := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2, if_pos h2]; exact packFermTopBits_len w bits n
  · simp only [dif_neg h2, if_neg h2, Circuit.pure_output_eq, List.length_map]

private theorem topRows_elab (w : ℕ) (bits : List Wire) :
    ElabSpec (fermTopRows w bits)
      (if 2 ≤ w then packFermTopBitsAnds bits.length else 0) := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2, if_pos h2]; exact packFermTopBits_elab w bits
  · simp only [dif_neg h2, if_neg h2]; exact ElabSpec.pure _

private theorem assertZeroModRowsFermTop_cost {w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ) :
    CostIs (assertZeroModRowsFermTop hw baseRows topBits bias)
      (assertZeroModRowsFermTopCost w baseRows.length topBits.length bias) := by
  cases topBits with
  | nil => exact assertZeroModRows_cost .ferm hw baseRows bias
  | cons b0 t1 =>
      cases t1 with
      | nil => exact assertZeroModRowsFerm1Bit_cost hw baseRows b0 bias
      | cons b1 rest =>
          exact costIs_eq (costIs_bind_pred (topRows_cost w rest) (topRows_output_len w rest) fun rs hrl =>
            costIs_eq (assertZeroModRowsFerm2Bits_cost hw (baseRows ++ rs) b0 b1 bias)
              (by rw [List.length_append, hrl])) rfl

private theorem assertZeroModRowsFermTop_elab {w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ) :
    ElabSpec (assertZeroModRowsFermTop hw baseRows topBits bias)
      (assertZeroModRowsFermTopElab w baseRows.length topBits.length) := by
  cases topBits with
  | nil => exact ElabSpec.eq (assertZeroModRows_elab .ferm hw baseRows bias) rfl
  | cons b0 t1 =>
      cases t1 with
      | nil => exact ElabSpec.eq (assertZeroModRowsFerm1Bit_elab baseRows b0 bias) rfl
      | cons b1 rest =>
          exact ElabSpec.eq (elabSpec_bind_pred (topRows_elab w rest) (topRows_output_len w rest) fun rs hrl =>
            ElabSpec.eq (assertZeroModRowsFerm2Bits_elab hw (baseRows ++ rs) b0 b1 bias)
              (by rw [List.length_append, hrl])) rfl

private theorem topRows_checked {aff : Prop} (w : ℕ) (bits : List Wire)
    (hbits : aff → ∀ b ∈ bits, Affine b) :
    Checked aff (fermTopRows w bits) (fun rs => ∀ x ∈ rs, GF2Core.AffineW x) := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2]
    exact Checked.weaken (packFermTopBits_checked w bits hbits) fun _ hrs => hrs.2
  · simp only [dif_neg h2]
    refine Checked.pure _ fun h x hx => ?_
    simp only [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    exact affine_bitScaleWord w (hbits h b hb) 1

private theorem assertZeroModRowsFermTop_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ)
    (hbase : aff → ∀ x ∈ baseRows, GF2Core.AffineW x)
    (htop : aff → ∀ b ∈ topBits, Affine b) :
    Checked aff (assertZeroModRowsFermTop hw baseRows topBits bias) (fun _ => True) := by
  cases topBits with
  | nil => exact assertZeroModRows_checked .ferm hw baseRows bias hbase
  | cons b0 t1 =>
      cases t1 with
      | nil => exact assertZeroModRowsFerm1Bit_checked baseRows b0 bias hbase (fun h => htop h b0 (by simp))
      | cons b1 rest =>
          refine Checked.bind (topRows_checked w rest (fun h b hb => htop h b (by simp [hb]))) fun rs hrs =>
            assertZeroModRowsFerm2Bits_checked hw (baseRows ++ rs) b0 b1 bias
              (fun h x hx => by rcases List.mem_append.mp hx with hx | hx; exact hbase h x hx; exact hrs h x hx)
              (fun h => htop h b0 (by simp))
              (fun h => htop h b1 (by simp))

private theorem topRows_safe {n : ℕ} (w : ℕ) (bits : List Wire)
    (hbits : ∀ b ∈ bits, Reads n b) :
    Safe n (fermTopRows w bits) (fun m' rs => ∀ x ∈ rs, ReadsW m' x) := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2]
    exact Safe.weaken (packFermTopBits_safe w bits hbits) fun _ _ hrs => hrs.2
  · simp only [dif_neg h2]
    refine Safe.pure _ fun m' hm' x hx => ?_
    simp only [List.mem_map] at hx
    rcases hx with ⟨b, hb, rfl⟩
    exact (reads_bitScaleWord w (hbits b hb) 1).mono hm'

private theorem assertZeroModRowsFermTop_safe {n w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ)
    (hbase : ∀ x ∈ baseRows, ReadsW n x)
    (htop : ∀ b ∈ topBits, Reads n b) :
    Safe n (assertZeroModRowsFermTop hw baseRows topBits bias) (fun _ _ => True) := by
  cases topBits with
  | nil => exact assertZeroModRows_safe .ferm hw baseRows bias hbase
  | cons b0 t1 =>
      cases t1 with
      | nil => exact assertZeroModRowsFerm1Bit_safe baseRows b0 bias hbase (htop b0 (by simp))
      | cons b1 rest =>
          refine Safe.bind (topRows_safe w rest (fun b hb => htop b (by simp [hb]))) fun _ hm' rs hrs =>
            assertZeroModRowsFerm2Bits_safe hw (baseRows ++ rs) b0 b1 bias
              (fun x hx => by rcases List.mem_append.mp hx with hx | hx; exact fun i hi => (hbase x hx i hi).mono hm'; exact hrs x hx)
              ((htop b0 (by simp)).mono hm')
              ((htop b1 (by simp)).mono hm')

private theorem listWordSum_map_bit0Word' (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (bits : List Wire) :
    listWordSum env (bits.map (bit0Word w)) = wireListVal env bits := by
  induction bits with
  | nil => simp [listWordSum, wireListVal]
  | cons b bs ih =>
      simp only [List.map_cons, listWordSum, wireListVal, List.sum_cons] at ih ⊢
      rw [wordVal_bit0Word env hw b, ih]; push_cast; rfl

private theorem topRows_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (bits : List Wire) :
    soundJudge env (fermTopRows w bits) (fun rs => listWordSum env rs = wireListVal env bits) := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2]
    exact soundJudge.weaken (packFermTopBits_sound env h2 bits) fun _ hrs => hrs.2
  · simp only [dif_neg h2]
    exact soundJudge.pure _ (listWordSum_map_bit0Word' env hw bits)

private theorem topRows_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (bits : List Wire) :
    completeJudge env (fermTopRows w bits) (fun rs => listWordSum env.toEnvironment rs = wireListVal env.toEnvironment bits) := by
  unfold fermTopRows; by_cases h2 : 2 ≤ w
  · simp only [dif_pos h2]
    exact completeJudge.weaken (packFermTopBits_complete env h2 bits) fun _ hrs => hrs.2
  · simp only [dif_neg h2]
    exact completeJudge.pure _ (listWordSum_map_bit0Word' env.toEnvironment hw bits)

private theorem assertZeroModRowsFermTop_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ) :
    soundJudge env (assertZeroModRowsFermTop hw baseRows topBits bias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (listWordSum env baseRows + (wireListVal env topBits : ℤ) - bias)) := by
  cases topBits with
  | nil =>
      refine soundJudge.weaken (assertZeroModRows_sound .ferm env hw baseRows bias) fun _ hdvd => ?_
      simpa [wireListVal] using hdvd
  | cons b0 t1 =>
      cases t1 with
      | nil =>
          refine soundJudge.weaken (assertZeroModRowsFerm1Bit_sound env hw baseRows b0 bias) fun _ hdvd => ?_
          simpa [wireListVal] using hdvd
      | cons b1 rest =>
          refine soundJudge.bind (topRows_sound env hw rest) fun rs hrs =>
            soundJudge.weaken (assertZeroModRowsFerm2Bits_sound env hw (baseRows ++ rs) b0 b1 bias) fun _ hdvd => ?_
          rw [listWordSum_append, hrs] at hdvd
          have hsum : (wireListVal env (b0 :: b1 :: rest) : ℤ) =
              ((b0.eval env).val : ℤ) + ((b1.eval env).val : ℤ) + (wireListVal env rest : ℤ) := by
            simp only [wireListVal, List.map_cons, List.sum_cons]; push_cast; ring
          rw [hsum]; convert hdvd using 1; ring

private theorem assertZeroModRowsFermTop_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (baseRows : List (Word w)) (topBits : List Wire) (bias : ℤ)
    (hdvd : (modVal .ferm w : ℤ) ∣
      (listWordSum env.toEnvironment baseRows + (wireListVal env.toEnvironment topBits : ℤ) - bias)) :
    completeJudge env (assertZeroModRowsFermTop hw baseRows topBits bias) (fun _ => True) := by
  cases topBits with
  | nil =>
      exact assertZeroModRows_complete .ferm env hw baseRows bias (by simpa [wireListVal] using hdvd)
  | cons b0 t1 =>
      cases t1 with
      | nil =>
          exact assertZeroModRowsFerm1Bit_complete env hw baseRows b0 bias (by simpa [wireListVal] using hdvd)
      | cons b1 rest =>
          refine completeJudge.bind (topRows_complete env hw rest) fun rs hrs =>
            assertZeroModRowsFerm2Bits_complete env hw (baseRows ++ rs) b0 b1 bias ?_
          rw [listWordSum_append, hrs]
          have hsum : (wireListVal env.toEnvironment (b0 :: b1 :: rest) : ℤ) =
              ((b0.eval env.toEnvironment).val : ℤ) + ((b1.eval env.toEnvironment).val : ℤ) +
                (wireListVal env.toEnvironment rest : ℤ) := by
            simp only [wireListVal, List.map_cons, List.sum_cons]; push_cast; ring
          rw [hsum] at hdvd; convert hdvd using 1; ring

theorem assertScaledF_cost {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    CostIs (assertScaledF hw c k rs bits bias) (assertScaledFCost w c rs.length bits.length bias) := by
  unfold assertScaledF assertScaledFCost
  split
  · refine costIs_eq (CostIs.bind (SplitFerm.raw_cost _) fun z =>
      costIs_eq (c₂ := assertZeroModRowsFermTopCost w (rs.length + SplitFerm.length w c) bits.length
        (bias + SplitFerm.correction w c))
        (assertZeroModRowsFermTop_cost hw _ bits _)
        (by simp only [List.length_append, SplitFerm.remaining_len])) ?_
    simp only [SplitFerm.first_len]
  · exact costIs_eq (assertZeroModRowsFermTop_cost hw _ bits _)
      (by simp only [List.length_append, nafFermRows_len])

theorem assertScaledF_elab {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    ElabSpec (assertScaledF hw c k rs bits bias) (assertScaledFElab w c rs.length bits.length) := by
  unfold assertScaledF assertScaledFElab
  split
  · refine ElabSpec.eq (ElabSpec.bind (SplitFerm.raw_elab _) fun z =>
      ElabSpec.eq (l₂ := assertZeroModRowsFermTopElab w (rs.length + SplitFerm.length w c) bits.length)
        (assertZeroModRowsFermTop_elab hw _ bits _)
        (by simp only [List.length_append, SplitFerm.remaining_len])) ?_
    simp only [SplitFerm.first_len]
  · exact ElabSpec.eq (assertZeroModRowsFermTop_elab hw _ bits _)
      (by simp only [List.length_append, nafFermRows_len])

theorem assertScaledF_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) (hk : aff → GF2Core.AffineW k)
    (hrs : aff → ∀ x ∈ rs, GF2Core.AffineW x) (hbits : aff → ∀ b ∈ bits, Affine b) :
    Checked aff (assertScaledF hw c k rs bits bias) (fun _ => True) := by
  unfold assertScaledF
  split
  · refine Checked.bind (SplitFerm.raw_checked _ (fun h => SplitFerm.first_affine c (hk h))) fun z hz =>
      assertZeroModRowsFermTop_checked hw _ bits _ (fun h x hx => ?_) hbits
    rcases List.mem_append.mp hx with hx|hx
    · exact hrs h x hx
    · exact SplitFerm.remaining_affine c (hk h) (hz h) x hx
  · refine assertZeroModRowsFermTop_checked hw _ bits _ (fun h x hx => ?_) hbits
    rcases List.mem_append.mp hx with hx|hx
    · exact hrs h x hx
    · exact affine_nafFermRows _ (hk h) x hx

theorem assertScaledF_safe {n w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) (hk : ReadsW n k)
    (hrs : ∀ x ∈ rs, ReadsW n x) (hbits : ∀ b ∈ bits, Reads n b) :
    Safe n (assertScaledF hw c k rs bits bias) (fun _ _ => True) := by
  unfold assertScaledF
  split
  · refine Safe.bind (SplitFerm.raw_safe _ (SplitFerm.first_reads c hk)) fun m hm z hz =>
      assertZeroModRowsFermTop_safe hw _ bits _ (fun x hx => ?_) (fun b hb => (hbits b hb).mono hm)
    rcases List.mem_append.mp hx with hx|hx
    · exact fun i hi => (hrs x hx i hi).mono hm
    · exact SplitFerm.remaining_reads c (fun i hi => (hk i hi).mono hm) hz x hx
  · refine assertZeroModRowsFermTop_safe hw _ bits _ (fun x hx => ?_) hbits
    rcases List.mem_append.mp hx with hx|hx
    · exact hrs x hx
    · exact reads_nafFermRows _ hk x hx

private theorem scaledF_congr (env : Environment K) {w c : ℕ} (hw : 1 ≤ w) (hg : SplitFerm.good w c)
    (k z : Word (w+1)) (rs : List (Word w)) (bits : List Wire) (bias : ℤ)
    (hz : (wordVal env z : ℤ) ≡ listWordSum env (SplitFerm.first c k) +
      ((((SplitFerm.first c k).length - 2) * csaBias .ferm : ℕ) : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (rs ++ SplitFerm.remaining c k z) + (wireListVal env bits : ℤ) -
      (bias + SplitFerm.correction w c) ≡
      listWordSum env (rs ++ nafFermRows c k) + (wireListVal env bits : ℤ) - bias
      [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [listWordSum_append]
  have h := (SplitFerm.congr_rows env hw hg k z hz).add_right
    (listWordSum env rs + (wireListVal env bits : ℤ) - (bias + SplitFerm.correction w c))
  convert h using 1 <;> ring

theorem assertScaledF_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    soundJudge env (assertScaledF hw c k rs bits bias) (fun _ =>
      (modVal .ferm w : ℤ) ∣ (listWordSum env (rs ++ nafFermRows c k) + (wireListVal env bits : ℤ) - bias)) := by
  unfold assertScaledF
  split
  · rename_i hg
    refine soundJudge.bind (SplitFerm.raw_sound env hw _) fun z hz =>
      soundJudge.weaken (assertZeroModRowsFermTop_sound env hw _ bits _) fun _ hd => ?_
    exact Int.modEq_zero_iff_dvd.mp ((scaledF_congr env hw hg k z rs bits bias hz).symm.trans
      (Int.modEq_zero_iff_dvd.mpr hd))
  · exact assertZeroModRowsFermTop_sound env hw _ bits _

theorem assertScaledF_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (c : ℕ) (k : Word (w+1)) (rs : List (Word w)) (bits : List Wire) (bias : ℤ)
    (hd : (modVal .ferm w : ℤ) ∣ (listWordSum env.toEnvironment (rs ++ nafFermRows c k) +
      (wireListVal env.toEnvironment bits : ℤ) - bias)) :
    completeJudge env (assertScaledF hw c k rs bits bias) (fun _ => True) := by
  unfold assertScaledF
  split
  · rename_i hg
    refine completeJudge.bind (SplitFerm.raw_complete env hw _) fun z hz =>
      assertZeroModRowsFermTop_complete env hw _ bits _ ?_
    exact Int.modEq_zero_iff_dvd.mp ((scaledF_congr env.toEnvironment hw hg k z rs bits bias hz).trans
      (Int.modEq_zero_iff_dvd.mpr hd))
  · exact assertZeroModRowsFermTop_complete env hw _ bits _ hd

/-- Product, scaled quotient and linear terms with one fewer reduction row. -/
def jointCheck {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) : Circuit K Unit := do
  let qr ← Combo.comboRows c a b k
  assertZeroModRowsFermTop hw (qr ++ rs) bits (Combo.comboBias w c + bias)

def jointCheckCost (w c n t : ℕ) (bias : ℤ) : Count :=
  Combo.comboCost w c + assertZeroModRowsFermTopCost w (Combo.comboCount w c + n) t
    (Combo.comboBias w c + bias)

def jointCheckElab (w c n t : ℕ) : ℕ :=
  Combo.comboElab w c + assertZeroModRowsFermTopElab w (Combo.comboCount w c + n) t

theorem jointCheck_cost {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    CostIs (jointCheck hw c a b k rs bits bias) (jointCheckCost w c rs.length bits.length bias) := by
  unfold jointCheck jointCheckCost
  refine costIs_bind_pred (Combo.comboRows_cost c a b k) (Combo.comboRows_output_len c a b k)
    fun qr hqr => costIs_eq (assertZeroModRowsFermTop_cost hw _ bits _) ?_
  rw [List.length_append, hqr]

theorem jointCheck_elab {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ) :
    ElabSpec (jointCheck hw c a b k rs bits bias) (jointCheckElab w c rs.length bits.length) := by
  unfold jointCheck jointCheckElab
  refine elabSpec_bind_pred (Combo.comboRows_elab c a b k) (Combo.comboRows_output_len c a b k)
    fun qr hqr => ElabSpec.eq (assertZeroModRowsFermTop_elab hw _ bits _) ?_
  rw [List.length_append, hqr]

theorem jointCheck_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b) (hk : aff → GF2Core.AffineW k)
    (hrs : aff → ∀ x ∈ rs, GF2Core.AffineW x) (hbits : aff → ∀ b ∈ bits, Affine b) :
    Checked aff (jointCheck hw c a b k rs bits bias) (fun _ => True) := by
  refine Checked.bind (Combo.comboRows_checked c a b k ha hb hk) fun qr hqr =>
    assertZeroModRowsFermTop_checked hw _ bits _ (fun h x hx => ?_) hbits
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr h x hx
  · exact hrs h x hx

theorem jointCheck_safe {n w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias : ℤ)
    (ha : ReadsW n a) (hb : ReadsW n b) (hk : ReadsW n k)
    (hrs : ∀ x ∈ rs, ReadsW n x) (hbits : ∀ b ∈ bits, Reads n b) :
    Safe n (jointCheck hw c a b k rs bits bias) (fun _ _ => True) := by
  refine Safe.bind (Combo.comboRows_safe c a b k ha hb hk) fun m hm qr hqr =>
    assertZeroModRowsFermTop_safe hw _ bits _ (fun x hx => ?_) (fun v hv => (hbits v hv).mono hm)
  rcases List.mem_append.mp hx with hx | hx
  · exact hqr x hx
  · exact (hrs x hx).mono hm

private theorem jointCheck_congr (e : Environment K) {w : ℕ} (c : ℕ) (a b k : Word (w+1))
    (rs qr : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hqr : listWordSum e qr ≡ (wordVal e a : ℤ) * wordVal e b +
      listWordSum e (nafFermRows c k) + Combo.comboBias w c [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum e (qr ++ rs) + (wireListVal e bits : ℤ) - (Combo.comboBias w c + bias) ≡
      va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + (wireListVal e bits : ℤ) - bias
      [ZMOD (modVal .ferm w : ℤ)] := by
  rw [listWordSum_append]
  have h := hqr.trans (((ha.mul hb).add_right _).add_right _)
  convert h.add_right (listWordSum e rs + (wireListVal e bits : ℤ) - (Combo.comboBias w c + bias)) using 1 <;> ring

theorem jointCheck_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge e (jointCheck hw c a b k rs bits bias) (fun _ => (modVal .ferm w : ℤ) ∣
      (va*vb + listWordSum e rs + listWordSum e (nafFermRows c k) + (wireListVal e bits : ℤ) - bias)) := by
  refine soundJudge.bind (Combo.comboRows_sound e hw c a b k) fun qr hqr =>
    soundJudge.weaken (assertZeroModRowsFermTop_sound e hw _ bits _) fun _ hd => ?_
  exact Int.modEq_zero_iff_dvd.mp ((jointCheck_congr e c a b k rs qr bits bias va vb ha hb hqr).symm.trans
    (Int.modEq_zero_iff_dvd.mpr hd))

theorem jointCheck_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (a b k : Word (w+1))
    (rs : List (Word w)) (bits : List Wire) (bias va vb : ℤ)
    (ha : (wordVal e.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal e.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hd : (modVal .ferm w : ℤ) ∣ (va*vb + listWordSum e.toEnvironment rs +
      listWordSum e.toEnvironment (nafFermRows c k) + (wireListVal e.toEnvironment bits : ℤ) - bias)) :
    completeJudge e (jointCheck hw c a b k rs bits bias) (fun _ => True) := by
  refine completeJudge.bind (Combo.comboRows_complete e hw c a b k) fun qr hqr =>
    assertZeroModRowsFermTop_complete e hw _ bits _ ?_
  exact Int.modEq_zero_iff_dvd.mp ((jointCheck_congr e.toEnvironment c a b k rs qr bits bias va vb ha hb hqr).trans
    (Int.modEq_zero_iff_dvd.mpr hd))

theorem separateFermQuadLinZero_cost {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    CostIs (separateFermQuadLinZero hw q pos neg k qConst cBias)
      (separateFermQuadLinZeroCost w (mersQuadKind q) pos.length neg.length qConst cBias) := by
  let qNeg := negModConst .ferm w qConst
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  have htopLen : topBits.length = pos.length + neg.length := by simp [topBits]
  have htail : ∀ (qrows : List (Word w)) (qLen : ℕ) (qBias : ℤ), qrows.length = qLen →
      CostIs (assertScaledF hw qNeg k (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y)))
        topBits (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w qNeg - cBias))
        (assertScaledFCost w qNeg (qLen + pos.length + neg.length)
          (pos.length + neg.length) (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w qNeg - cBias)) := by
    intro qrows qLen qBias hql
    refine costIs_eq (assertScaledF_cost hw qNeg k _ topBits _) ?_
    rw [List.length_append, List.length_append, List.length_map, List.length_map, hql, htopLen]
  rcases q with _ | ⟨a, _ | b⟩
  · refine costIs_eq (costIs_bind_pred (CostIs.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql => by
      obtain rfl := List.length_eq_zero_iff.mp hql
      exact htail [] 0 0 rfl) ?_
    simp [separateFermQuadLinZeroCost, qNeg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]
    rfl
  · refine costIs_eq (costIs_bind_pred (signedSqrFermRows_cost hw a) (signedSqrFermRows_output_len hw a) fun qrows hql =>
      htail qrows (signedSqrFermRowCount w) (signedSqrFermBias w) hql) ?_
    simp only [separateFermQuadLinZeroCost, qNeg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]
  · refine costIs_eq (costIs_bind_pred (signedMulFermRows_cost a b) (signedMulFermRows_output_len a b) fun qrows hql =>
      htail qrows (signedMulFermRowCount w) (signedMulFermBias w) hql) ?_
    simp only [separateFermQuadLinZeroCost, qNeg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]

theorem separateFermQuadLinZero_elab {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (separateFermQuadLinZero hw q pos neg k qConst cBias)
      (separateFermQuadLinZeroElab w (mersQuadKind q) pos.length neg.length qConst cBias) := by
  let qNeg := negModConst .ferm w qConst
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  have htopLen : topBits.length = pos.length + neg.length := by simp [topBits]
  have htail : ∀ (qrows : List (Word w)) (qLen : ℕ) (qBias : ℤ), qrows.length = qLen →
      ElabSpec (assertScaledF hw qNeg k (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y)))
        topBits (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w qNeg - cBias))
        (assertScaledFElab w qNeg (qLen + pos.length + neg.length)
          (pos.length + neg.length)) := by
    intro qrows qLen qBias hql
    refine ElabSpec.eq (assertScaledF_elab hw qNeg k _ topBits _) ?_
    rw [List.length_append, List.length_append, List.length_map, List.length_map, hql, htopLen]
  rcases q with _ | ⟨a, _ | b⟩
  · refine ElabSpec.eq (elabSpec_bind_pred (ElabSpec.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql => by
      obtain rfl := List.length_eq_zero_iff.mp hql
      exact htail [] 0 0 rfl) ?_
    simp [separateFermQuadLinZeroElab, qNeg, mersQuadKind, quadFermRowCount, quadFermAnds]
  · refine ElabSpec.eq (elabSpec_bind_pred (signedSqrFermRows_elab hw a) (signedSqrFermRows_output_len hw a) fun qrows hql =>
      htail qrows (signedSqrFermRowCount w) (signedSqrFermBias w) hql) ?_
    simp only [separateFermQuadLinZeroElab, qNeg, mersQuadKind, quadFermRowCount, quadFermAnds]
  · refine ElabSpec.eq (elabSpec_bind_pred (signedMulFermRows_elab a b) (signedMulFermRows_output_len a b) fun qrows hql =>
      htail qrows (signedMulFermRowCount w) (signedMulFermBias w) hql) ?_
    simp only [separateFermQuadLinZeroElab, qNeg, mersQuadKind, quadFermRowCount, quadFermAnds]

theorem assertMersQuadLinZero_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (pos neg : List (Word w)) (k : Word w) (qConst : ℕ) (cBias : ℤ)
    (hq : aff → match q with | none => True | some (a, some b) => GF2Core.AffineW a ∧ GF2Core.AffineW b | some (a, none) => GF2Core.AffineW a)
    (hpos : aff → ∀ x ∈ pos, GF2Core.AffineW x)
    (hneg : aff → ∀ x ∈ neg, GF2Core.AffineW x)
    (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMersQuadLinZero hw q pos neg k qConst cBias) (fun _ => True) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (qrows : List (Word w)), (aff → ∀ x ∈ qrows, GF2Core.AffineW x) →
      Checked aff (assertScaled hw (negModConst .mers w qConst) k (qrows ++ pos ++ neg.map notWord) (qBias - cBias)) (fun _ => True) := by
    intro qrows hqr
    refine assertScaled_checked hw (negModConst .mers w qConst) k _ (qBias - cBias) hk fun h x hx => ?_
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ((hx | hx) | ⟨y, hy, rfl⟩)
    · exact hqr h x hx
    · exact hpos h x hx
    · exact affine_notWord (hneg h y hy)
  rcases q with _ | ⟨a, _ | b⟩
  · exact Checked.bind (Checked.pure _ fun _ _ hx => by cases hx) fun _ hqr => htail _ hqr
  · exact Checked.bind (xorSqrMersRows_checked hw a hq) fun _ hqr => htail _ (fun h => (hqr h).2)
  · exact Checked.bind (mulMersRowsOpt_checked a b (fun h => (hq h).1) (fun h => (hq h).2)) fun _ hqr => htail _ (fun h => (hqr h).2)

theorem assertMersQuadLinZero_safe {n w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (pos neg : List (Word w)) (k : Word w) (qConst : ℕ) (cBias : ℤ)
    (hq : match q with | none => True | some (a, some b) => ReadsW n a ∧ ReadsW n b | some (a, none) => ReadsW n a)
    (hpos : ∀ x ∈ pos, ReadsW n x) (hneg : ∀ x ∈ neg, ReadsW n x) (hk : ReadsW n k) :
    Safe n (assertMersQuadLinZero hw q pos neg k qConst cBias) (fun _ _ => True) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (m : ℕ), n ≤ m → ∀ (qrows : List (Word w)), (∀ x ∈ qrows, ReadsW m x) →
      Safe m (assertScaled hw (negModConst .mers w qConst) k (qrows ++ pos ++ neg.map notWord) (qBias - cBias)) (fun _ _ => True) := by
    intro m hm qrows hqr
    refine assertScaled_safe hw (negModConst .mers w qConst) k _ (qBias - cBias) (fun i hi => (hk i hi).mono hm) fun x hx => ?_
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ((hx | hx) | ⟨y, hy, rfl⟩)
    · exact hqr x hx
    · exact fun i hi => (hpos x hx i hi).mono hm
    · exact reads_notWord (fun i hi => (hneg y hy i hi).mono hm)
  rcases q with _ | ⟨a, _ | b⟩
  · exact Safe.bind (Safe.pure _ fun _ _ _ hx => by cases hx) fun _ hm _ hqr => htail _ hm _ hqr
  · exact Safe.bind (xorSqrMersRows_safe hw a hq) fun _ hm _ hqr => htail _ hm _ hqr.2
  · exact Safe.bind (mulMersRowsOpt_safe a b hq.1 hq.2) fun _ hm _ hqr => htail _ hm _ hqr.2

theorem separateFermQuadLinZero_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (hq : aff → match q with | none => True | some (a, some b) => GF2Core.AffineW a ∧ GF2Core.AffineW b | some (a, none) => GF2Core.AffineW a)
    (hpos : aff → ∀ x ∈ pos, GF2Core.AffineW x)
    (hneg : aff → ∀ x ∈ neg, GF2Core.AffineW x)
    (hk : aff → GF2Core.AffineW k) :
    Checked aff (separateFermQuadLinZero hw q pos neg k qConst cBias) (fun _ => True) := by
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  have htopBits : aff → ∀ b ∈ topBits, Affine b := by
    intro h b hb
    simp only [topBits, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact affine_add (affine_const 1) (hpos h x hx w (by omega))
    · exact hneg h y hy w (by omega)
  have htail : ∀ (qrows : List (Word w)) (bias : ℤ), (aff → ∀ x ∈ qrows, GF2Core.AffineW x) →
      Checked aff (assertScaledF hw (negModConst .ferm w qConst) k (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y))) topBits bias) (fun _ => True) := by
    intro qrows bias hqr
    refine assertScaledF_checked hw (negModConst .ferm w qConst) k _ topBits bias hk (fun h x hx => ?_) htopBits
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact hqr h x hx
    · exact fun i hi => by simpa [vpop] using hpos h y hy i (by omega)
    · exact affine_notWord (fun i hi => by simpa [vpop] using hneg h y hy i (by omega))
  rcases q with _ | ⟨a, _ | b⟩
  · exact Checked.bind (Checked.pure _ fun _ _ hx => by cases hx) fun _ hqr => htail _ _ hqr
  · exact Checked.bind (signedSqrFermRows_checked hw a hq) fun _ hqr => htail _ _ (fun h => (hqr h).2)
  · exact Checked.bind (signedMulFermRows_checked a b (fun h => (hq h).1) (fun h => (hq h).2)) fun _ hqr => htail _ _ (fun h => (hqr h).2)

theorem separateFermQuadLinZero_safe {n w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (hq : match q with | none => True | some (a, some b) => ReadsW n a ∧ ReadsW n b | some (a, none) => ReadsW n a)
    (hpos : ∀ x ∈ pos, ReadsW n x) (hneg : ∀ x ∈ neg, ReadsW n x) (hk : ReadsW n k) :
    Safe n (separateFermQuadLinZero hw q pos neg k qConst cBias) (fun _ _ => True) := by
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  have htopBits : ∀ {m : ℕ}, n ≤ m → ∀ b ∈ topBits, Reads m b := by
    intro m hm b hb
    simp only [topBits, List.mem_append, List.mem_map] at hb
    rcases hb with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Reads.add (Reads.const m 1) ((hpos x hx w (by omega)).mono hm)
    · exact (hneg y hy w (by omega)).mono hm
  have htail : ∀ (m : ℕ), n ≤ m → ∀ (qrows : List (Word w)) (bias : ℤ), (∀ x ∈ qrows, ReadsW m x) →
      Safe m (assertScaledF hw (negModConst .ferm w qConst) k (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y))) topBits bias) (fun _ _ => True) := by
    intro m hm qrows bias hqr
    refine assertScaledF_safe hw (negModConst .ferm w qConst) k _ topBits bias (fun i hi => (hk i hi).mono hm) (fun x hx => ?_) (htopBits hm)
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
    · exact hqr x hx
    · exact fun i hi => by simpa [vpop] using (hpos y hy i (by omega)).mono hm
    · exact reads_notWord (fun i hi => by simpa [vpop] using (hneg y hy i (by omega)).mono hm)
  rcases q with _ | ⟨a, _ | b⟩
  · exact Safe.bind (Safe.pure _ fun _ _ _ hx => by cases hx) fun _ hm _ hqr => htail _ hm _ _ hqr
  · exact Safe.bind (signedSqrFermRows_safe hw a hq) fun _ hm _ hqr => htail _ hm _ _ hqr.2
  · exact Safe.bind (signedMulFermRows_safe a b hq.1 hq.2) fun _ hm _ hqr => htail _ hm _ _ hqr.2

private theorem mers_quad_lin_congr (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {qrows pos neg : List (Word w)} {k : Word w} {qConst : ℕ} {qBias cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .mers w : ℤ)])
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) neg vneg)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env (qrows ++ pos ++ neg.map notWord ++ nafMersRows (negModConst .mers w qConst) k) - (qBias - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_pos_mod .mers env pos vpos hp
  have hneg := listWordSum_map_notWord_mers env neg vneg hn
  have hcm := (listWordSum_nafMersRows env hw (negModConst .mers w qConst) k).trans
    ((negModConst_mod .mers hw qConst).mul hk)
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (qBias - cBias)
  convert h1 using 1; ring

private theorem listWordSum_map_bit0Word (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (bits : List Wire) :
    listWordSum env (bits.map (bit0Word w)) = wireListVal env bits := by
  induction bits with
  | nil => simp [listWordSum, wireListVal]
  | cons b bs ih =>
      simp only [List.map_cons, listWordSum, wireListVal, List.sum_cons] at ih ⊢
      rw [wordVal_bit0Word env hw b, ih]; push_cast; rfl

private theorem ferm_quad_lin_congr (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {qrows topRows : List (Word w)} {pos neg : List (Word (w + 1))} {k : Word (w + 1)}
    {qConst : ℕ} {qBias cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)])
    (htop : listWordSum env topRows = wireListVal env (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])))
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y)) ++ topRows ++ nafFermRows (negModConst .ferm w qConst) k) -
      (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_fermPos_split env hw pos vpos hp
  have hneg := listWordSum_fermNeg_split env hw neg vneg hn
  have hcm := (listWordSum_nafFermRows env hw (negModConst .ferm w qConst) k).trans
    (((negModConst_mod .ferm hw qConst).mul hk).add_right (nafFermBias w (negModConst .ferm w qConst)))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right
    (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)
  have htopZ : (listWordSum env topRows : ℤ) =
      (wireListVal env (pos.map fun x => (1 : Wire) + x[w]) : ℤ) +
      (wireListVal env (neg.map fun y => y[w]) : ℤ) := by
    rw [htop]
    simp only [wireListVal, List.map_append, List.sum_append]
    push_cast; rfl
  convert h1 using 1
  · push_cast; rw [htopZ]; ring
  · ring

theorem assertMersQuadLinZero_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (pos neg : List (Word w)) (k : Word w)
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧
          (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * va)
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) neg vneg)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)]) :
    soundJudge env (assertMersQuadLinZero hw q pos neg k qConst cBias)
      (fun _ => (modVal .mers w : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias)) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (qrows : List (Word w)), listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .mers w : ℤ)] →
      soundJudge env (assertScaled hw (negModConst .mers w qConst) k (qrows ++ pos ++ neg.map notWord) (qBias - cBias))
        (fun _ => (modVal .mers w : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias)) := by
    intro qrows hqr
    refine soundJudge.weaken (assertScaled_sound env hw (negModConst .mers w qConst) k _ (qBias - cBias)) fun _ hdvd => ?_
    have h0 : listWordSum env (qrows ++ pos ++ neg.map notWord ++ nafMersRows (negModConst .mers w qConst) k) - (qBias - cBias) ≡
        0 [ZMOD (modVal .mers w : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdvd
    exact Int.modEq_zero_iff_dvd.mp ((mers_quad_lin_congr env hw hqr hp hn hk).symm.trans h0)
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact soundJudge.bind (soundJudge.pure _ (by simp [listWordSum, qBias])) fun _ hqr => htail _ hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact soundJudge.bind (xorSqrMersRows_sound env hw a) fun _ ⟨_, hqr⟩ => htail _ (by simpa [qBias] using hqr.trans (ha.mul ha))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact soundJudge.bind (mulMersRowsOpt_sound env a b) fun _ ⟨_, hqr⟩ =>
      htail _ (by
        have h' := (hqr.trans (ha.mul hb)).add_right (-mulMersBiasOpt w)
        simpa [qBias, add_assoc] using h')

theorem assertMersQuadLinZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (pos neg : List (Word w)) (k : Word w)
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧
          (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * va)
    (hp : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) neg vneg)
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)])
    (hzero : vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (assertMersQuadLinZero hw q pos neg k qConst cBias) (fun _ => True) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (qrows : List (Word w)), listWordSum env.toEnvironment qrows ≡ vq + qBias [ZMOD (modVal .mers w : ℤ)] →
      completeJudge env (assertScaled hw (negModConst .mers w qConst) k (qrows ++ pos ++ neg.map notWord) (qBias - cBias)) (fun _ => True) := by
    intro qrows hqr
    apply assertScaled_complete env hw (negModConst .mers w qConst) k _ (qBias - cBias)
    have hcon := mers_quad_lin_congr env.toEnvironment hw (qConst := qConst) (cBias := cBias) hqr hp hn hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact completeJudge.bind (completeJudge.pure _ (by simp [listWordSum, qBias])) fun _ hqr => htail _ hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact completeJudge.bind (xorSqrMersRows_complete env hw a) fun _ ⟨_, hqr⟩ => htail _ (by simpa [qBias] using hqr.trans (ha.mul ha))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact completeJudge.bind (mulMersRowsOpt_complete env a b) fun _ ⟨_, hqr⟩ =>
      htail _ (by
        have h' := (hqr.trans (ha.mul hb)).add_right (-mulMersBiasOpt w)
        simpa [qBias, add_assoc] using h')

private theorem ferm_quad_lin_congr_top (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {qrows : List (Word w)} {pos neg : List (Word (w + 1))} {k : Word (w + 1)}
    {qConst : ℕ} {qBias cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)])
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y)) ++ nafFermRows (negModConst .ferm w qConst) k) +
      (wireListVal env (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) : ℤ) -
      (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_fermPos_split env hw pos vpos hp
  have hneg := listWordSum_fermNeg_split env hw neg vneg hn
  have hcm := (listWordSum_nafFermRows env hw (negModConst .ferm w qConst) k).trans
    (((negModConst_mod .ferm hw qConst).mul hk).add_right (nafFermBias w (negModConst .ferm w qConst)))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right
    (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)
  have htopZ : (wireListVal env (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) : ℤ) =
      (wireListVal env (pos.map fun x => (1 : Wire) + x[w]) : ℤ) +
      (wireListVal env (neg.map fun y => y[w]) : ℤ) := by
    simp only [wireListVal, List.map_append, List.sum_append]
    push_cast; rfl
  convert h1 using 1
  · push_cast; rw [htopZ]; ring
  · ring

theorem separateFermQuadLinZero_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1))
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (separateFermQuadLinZero hw q pos neg k qConst cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias)) := by
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  have htail : ∀ (qrows : List (Word w)) (qBias : ℤ),
      listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)] →
      soundJudge env (assertScaledF hw (negModConst .ferm w qConst) k
        (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y)))
        topBits (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias))
        (fun _ => (modVal .ferm w : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias)) := by
    intro qrows qBias hqr
    refine soundJudge.weaken (assertScaledF_sound env hw (negModConst .ferm w qConst) k _ topBits _) fun _ hdvd => ?_
    have h0 := Int.modEq_zero_iff_dvd.mpr hdvd
    exact Int.modEq_zero_iff_dvd.mp ((ferm_quad_lin_congr_top env hw hqr hp hn hk).symm.trans h0)
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact soundJudge.bind (soundJudge.pure _ (by simp [listWordSum])) fun _ hqr => htail _ 0 hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact soundJudge.bind (signedSqrFermRows_sound env hw a) fun _ ⟨_, hqr⟩ =>
      htail _ (signedSqrFermBias w) (hqr.trans ((ha.mul ha).add_right _))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact soundJudge.bind (signedMulFermRows_sound env hw a b) fun _ ⟨_, hqr⟩ =>
      htail _ (signedMulFermBias w) (hqr.trans ((ha.mul hb).add_right _))

theorem separateFermQuadLinZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1))
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hp : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg)
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hzero : vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (separateFermQuadLinZero hw q pos neg k qConst cBias) (fun _ => True) := by
  let topBits := pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])
  have htail : ∀ (qrows : List (Word w)) (qBias : ℤ),
      listWordSum env.toEnvironment qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)] →
      completeJudge env (assertScaledF hw (negModConst .ferm w qConst) k
        (qrows ++ pos.map vpop ++ neg.map (fun y => notWord (vpop y)))
        topBits (qBias + (pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias))
        (fun _ => True) := by
    intro qrows qBias hqr
    apply assertScaledF_complete env hw (negModConst .ferm w qConst) k _ topBits _
    have hcon := ferm_quad_lin_congr_top env.toEnvironment hw (qConst := qConst) (cBias := cBias) hqr hp hn hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact completeJudge.bind (completeJudge.pure _ (by simp [listWordSum])) fun _ hqr => htail _ 0 hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact completeJudge.bind (signedSqrFermRows_complete env hw a) fun _ ⟨_, hqr⟩ =>
      htail _ (signedSqrFermBias w) (hqr.trans ((ha.mul ha).add_right _))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact completeJudge.bind (signedMulFermRows_complete env hw a b) fun _ ⟨_, hqr⟩ =>
      htail _ (signedMulFermBias w) (hqr.trans ((ha.mul hb).add_right _))

def assertFermQuadLinZero {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit :=
  match q with
  | some (a, some b) => jointCheck hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)
  | _ => separateFermQuadLinZero hw q pos neg k qConst cBias

def assertFermQuadLinZeroCost (w : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : Count :=
  match qk with
  | .mul => jointCheckCost w (negModConst .ferm w qConst) (nPos + nNeg) (nPos + nNeg) ((nPos : ℤ) - 2 * (nNeg : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)
  | _ => separateFermQuadLinZeroCost w qk nPos nNeg qConst cBias

def assertFermQuadLinZeroElab (w : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : ℕ :=
  match qk with
  | .mul => jointCheckElab w (negModConst .ferm w qConst) (nPos + nNeg) (nPos + nNeg)
  | _ => separateFermQuadLinZeroElab w qk nPos nNeg qConst cBias

theorem assertFermQuadLinZero_cost {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertFermQuadLinZero hw q pos neg k qConst cBias)
      (assertFermQuadLinZeroCost w (mersQuadKind q) pos.length neg.length qConst cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinZero_cost hw none pos neg k qConst cBias
  · exact separateFermQuadLinZero_cost hw (some (a, none)) pos neg k qConst cBias
  · refine costIs_eq (jointCheck_cost hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)) ?_
    simp only [assertFermQuadLinZeroCost, mersQuadKind, List.length_append, List.length_map]

theorem assertFermQuadLinZero_elab {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertFermQuadLinZero hw q pos neg k qConst cBias)
      (assertFermQuadLinZeroElab w (mersQuadKind q) pos.length neg.length qConst cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinZero_elab hw none pos neg k qConst cBias
  · exact separateFermQuadLinZero_elab hw (some (a, none)) pos neg k qConst cBias
  · refine ElabSpec.eq (jointCheck_elab hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)) ?_
    simp only [assertFermQuadLinZeroElab, mersQuadKind, List.length_append, List.length_map]

theorem assertFermQuadLinZero_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (hq : aff → match q with | none => True | some (a, some b) => GF2Core.AffineW a ∧ GF2Core.AffineW b | some (a, none) => GF2Core.AffineW a)
    (hpos : aff → ∀ x ∈ pos, GF2Core.AffineW x)
    (hneg : aff → ∀ x ∈ neg, GF2Core.AffineW x)
    (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertFermQuadLinZero hw q pos neg k qConst cBias) (fun _ => True) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinZero_checked hw none pos neg k qConst cBias hq hpos hneg hk
  · exact separateFermQuadLinZero_checked hw (some (a, none)) pos neg k qConst cBias hq hpos hneg hk
  · refine jointCheck_checked hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)
      (fun h => (hq h).1) (fun h => (hq h).2) hk (fun h x hx => ?_) (fun h v hv => ?_)
    · simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact fun i hi => by simpa [vpop] using hpos h y hy i (by omega)
      · exact affine_notWord (fun i hi => by simpa [vpop] using hneg h y hy i (by omega))
    · simp only [List.mem_append, List.mem_map] at hv
      rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact affine_add (affine_const 1) (hpos h y hy w (by omega))
      · exact hneg h y hy w (by omega)

theorem assertFermQuadLinZero_safe {n w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1)) (qConst : ℕ) (cBias : ℤ)
    (hq : match q with | none => True | some (a, some b) => ReadsW n a ∧ ReadsW n b | some (a, none) => ReadsW n a)
    (hpos : ∀ x ∈ pos, ReadsW n x) (hneg : ∀ x ∈ neg, ReadsW n x) (hk : ReadsW n k) :
    Safe n (assertFermQuadLinZero hw q pos neg k qConst cBias) (fun _ _ => True) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinZero_safe hw none pos neg k qConst cBias hq hpos hneg hk
  · exact separateFermQuadLinZero_safe hw (some (a, none)) pos neg k qConst cBias hq hpos hneg hk
  · refine jointCheck_safe hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias)
      hq.1 hq.2 hk (fun x hx => ?_) (fun v hv => ?_)
    · simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact fun i hi => by simpa [vpop] using hpos y hy i (by omega)
      · exact reads_notWord (fun i hi => by simpa [vpop] using hneg y hy i (by omega))
    · simp only [List.mem_append, List.mem_map] at hv
      rcases hv with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact (Reads.const n 1).add (hpos y hy w (by omega))
      · exact hneg y hy w (by omega)

theorem assertFermQuadLinZero_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1))
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hp : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (assertFermQuadLinZero hw q pos neg k qConst cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias)) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinZero_sound env hw none pos neg k qConst cBias vq vk vpos vneg hq hp hn hk
  · exact separateFermQuadLinZero_sound env hw (some (a, none)) pos neg k qConst cBias vq vk vpos vneg hq hp hn hk
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    have hc := ferm_quad_lin_congr_top env hw (qrows := []) (vq := va * vb)
      (qConst := qConst) (qBias := -(va * vb)) (cBias := cBias) (by simp [listWordSum]) hp hn hk
    have hm : va * vb + listWordSum env (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) + listWordSum env (nafFermRows (negModConst .ferm w qConst) k)
        + (wireListVal env (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) : ℤ) - ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias) ≡
        va * vb + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .ferm w : ℤ)] := by
      convert hc using 1 <;> simp only [listWordSum_append, listWordSum, wireListVal, List.map_nil, List.sum_nil, Nat.cast_zero] <;> ring
    refine soundJudge.weaken (jointCheck_sound env hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias) va vb ha hb) (fun _ hd => ?_)
    exact Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))

theorem assertFermQuadLinZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (pos neg : List (Word (w + 1))) (k : Word (w + 1))
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hp : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) pos vpos)
    (hn : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) neg vneg)
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hzero : vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (assertFermQuadLinZero hw q pos neg k qConst cBias) (fun _ => True) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinZero_complete env hw none pos neg k qConst cBias vq vk vpos vneg hq hp hn hk hzero
  · exact separateFermQuadLinZero_complete env hw (some (a, none)) pos neg k qConst cBias vq vk vpos vneg hq hp hn hk hzero
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    have hc := ferm_quad_lin_congr_top env.toEnvironment hw (qrows := []) (vq := va * vb)
      (qConst := qConst) (qBias := -(va * vb)) (cBias := cBias) (by simp [listWordSum]) hp hn hk
    have hm : va * vb + listWordSum env.toEnvironment (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) + listWordSum env.toEnvironment (nafFermRows (negModConst .ferm w qConst) k)
        + (wireListVal env.toEnvironment (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) : ℤ) - ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias) ≡
        va * vb + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .ferm w : ℤ)] := by
      convert hc using 1 <;> simp only [listWordSum_append, listWordSum, wireListVal, List.map_nil, List.sum_nil, Nat.cast_zero] <;> ring
    refine jointCheck_complete env hw (negModConst .ferm w qConst) a b k (pos.map vpop ++ neg.map (fun y => notWord (vpop y))) (pos.map (fun x => (1 : Wire) + x[w]) ++ neg.map (fun y => y[w])) ((pos.length : ℤ) - 2 * (neg.length : ℤ) + nafFermBias w (negModConst .ferm w qConst) - cBias) va vb ha hb ?_
    rw [hzero] at hm
    exact Int.modEq_zero_iff_dvd.mp hm

/-! ### PairVec & FermVec loops for `assertQuadLinZero` -/

def pairHeadM {w : ℕ} {ws : List ℕ} : PairVec (w :: ws) → Word w
  | .cons m _ _ => m

def pairHeadF {w : ℕ} {ws : List ℕ} : PairVec (w :: ws) → Word (w + 1)
  | .cons _ f _ => f

def pairTail {w : ℕ} {ws : List ℕ} : PairVec (w :: ws) → PairVec ws
  | .cons _ _ r => r

def fermHead {w : ℕ} {ws : List ℕ} : FermVec (w :: ws) → Word (w + 1)
  | .cons f _ => f

def fermTail {w : ℕ} {ws : List ℕ} : FermVec (w :: ws) → FermVec ws
  | .cons _ r => r

inductive PairQuad : List ℕ → Type
  | empty {ws : List ℕ} : PairQuad ws
  | mul {ws : List ℕ} (a b : PairVec ws) : PairQuad ws
  | sqr {ws : List ℕ} (a : PairVec ws) : PairQuad ws

def PairQuad.kind {ws : List ℕ} : PairQuad ws → RnsQuadKind
  | .empty => .empty
  | .mul _ _ => .mul
  | .sqr _ => .sqr

def PairQuad.headM {w : ℕ} {ws : List ℕ} : PairQuad (w :: ws) → Option (Word w × Option (Word w))
  | .empty => none
  | .mul a b => some (pairHeadM a, some (pairHeadM b))
  | .sqr a => some (pairHeadM a, none)

def PairQuad.headF {w : ℕ} {ws : List ℕ} : PairQuad (w :: ws) → Option (Word (w + 1) × Option (Word (w + 1)))
  | .empty => none
  | .mul a b => some (pairHeadF a, some (pairHeadF b))
  | .sqr a => some (pairHeadF a, none)

def PairQuad.tail {w : ℕ} {ws : List ℕ} : PairQuad (w :: ws) → PairQuad ws
  | .empty => .empty
  | .mul a b => .mul (pairTail a) (pairTail b)
  | .sqr a => .sqr (pairTail a)

def PairQuadAffine {ws : List ℕ} : PairQuad ws → Prop
  | .empty => True
  | .mul a b => PairAffine a ∧ PairAffine b
  | .sqr a => PairAffine a

def PairQuadReads (n : ℕ) {ws : List ℕ} : PairQuad ws → Prop
  | .empty => True
  | .mul a b => PairReads n a ∧ PairReads n b
  | .sqr a => PairReads n a

def PairQuadRepresents (env : Environment K) {ws : List ℕ} : PairQuad ws → ℤ → Prop
  | .empty, v => v = 0
  | .mul a b, v => ∃ va vb, PairRepresents env a va ∧ PairRepresents env b vb ∧ v = va * vb
  | .sqr a, v => ∃ va, PairRepresents env a va ∧ v = va * va

def assertPairQuadLinZero : {ws : List ℕ} → AllPos ws → PairQuad ws →
    List (PairVec ws) → List (PairVec ws) → PairVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, q, pos, neg, k, qConst, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertMersQuadLinZero hw q.headM (pos.map pairHeadM) (neg.map pairHeadM) (pairHeadM k) qConst cBias
    assertFermQuadLinZero hw q.headF (pos.map pairHeadF) (neg.map pairHeadF) (pairHeadF k) qConst cBias
    assertPairQuadLinZero (fun u hu => hws u (List.mem_cons_of_mem w hu))
      q.tail (pos.map pairTail) (neg.map pairTail) (pairTail k) qConst cBias

def assertPairQuadLinZeroCost : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → Count
  | [], _, _, _, _, _ => Count.zero
  | w :: ws, qk, nPos, nNeg, qConst, cBias =>
    assertMersQuadLinZeroCost w qk nPos nNeg qConst cBias +
    assertFermQuadLinZeroCost w qk nPos nNeg qConst cBias +
    assertPairQuadLinZeroCost ws qk nPos nNeg qConst cBias

def assertPairQuadLinZeroElab : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → ℕ
  | [], _, _, _, _, _ => 0
  | w :: ws, qk, nPos, nNeg, qConst, cBias =>
    assertMersQuadLinZeroElab w qk nPos nNeg qConst cBias +
    assertFermQuadLinZeroElab w qk nPos nNeg qConst cBias +
    assertPairQuadLinZeroElab ws qk nPos nNeg qConst cBias

private theorem mersQuadKind_headM {w : ℕ} {ws : List ℕ} (q : PairQuad (w :: ws)) :
    mersQuadKind q.headM = q.kind := by cases q <;> rfl

private theorem mersQuadKind_headF {w : ℕ} {ws : List ℕ} (q : PairQuad (w :: ws)) :
    mersQuadKind q.headF = q.kind := by cases q <;> rfl

private theorem pairQuad_tail_kind {w : ℕ} {ws : List ℕ} (q : PairQuad (w :: ws)) :
    q.tail.kind = q.kind := by cases q <;> rfl

theorem assertPairQuadLinZero_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
    (pos neg : List (PairVec ws)) (k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertPairQuadLinZero hws q pos neg k qConst cBias)
      (assertPairQuadLinZeroCost ws q.kind pos.length neg.length qConst cBias)
  | [], _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, q, pos, neg, k, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertMersQuadLinZero_cost (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst cBias) fun _ =>
       CostIs.bind (assertFermQuadLinZero_cost (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst cBias) fun _ =>
       assertPairQuadLinZero_cost _ q.tail (pos.map pairTail) (neg.map pairTail) (pairTail k) qConst cBias)
      (by simp [assertPairQuadLinZeroCost, mersQuadKind_headM, mersQuadKind_headF, pairQuad_tail_kind, count_add_assoc, add_assoc])

theorem assertPairQuadLinZero_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
    (pos neg : List (PairVec ws)) (k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertPairQuadLinZero hws q pos neg k qConst cBias)
      (assertPairQuadLinZeroElab ws q.kind pos.length neg.length qConst cBias)
  | [], _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, hws, q, pos, neg, k, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertMersQuadLinZero_elab (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst cBias) fun _ =>
       ElabSpec.bind (assertFermQuadLinZero_elab (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst cBias) fun _ =>
       assertPairQuadLinZero_elab _ q.tail (pos.map pairTail) (neg.map pairTail) (pairTail k) qConst cBias)
      (by simp [assertPairQuadLinZeroElab, mersQuadKind_headM, mersQuadKind_headF, pairQuad_tail_kind, count_add_assoc, add_assoc])

theorem assertPairQuadLinZero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (pos neg : List (PairVec ws)) (k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → PairQuadAffine q) → (aff → ∀ x ∈ pos, PairAffine x) →
      (aff → ∀ x ∈ neg, PairAffine x) → (aff → PairAffine k) →
      Checked aff (assertPairQuadLinZero hws q pos neg k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, q, pos, neg, .cons km kf kr, qConst, cBias, hq, hpos, hneg, hk => by
    refine Checked.bind (assertMersQuadLinZero_checked (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.1, (hq h).2.1⟩ | sqr a => cases a; exact (hq h).1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos h _ hy).1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg h _ hy).1)
      (fun h => (hk h).1)) fun _ _ => ?_
    refine Checked.bind (assertFermQuadLinZero_checked (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => cases a; exact (hq h).2.1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos h _ hy).2.1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg h _ hy).2.1)
      (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertPairQuadLinZero_checked _ q.tail (pos.map pairTail) (neg.map pairTail) kr qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => cases a; exact (hq h).2.2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos h _ hy).2.2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg h _ hy).2.2)
      (fun h => (hk h).2.2)

theorem assertPairQuadLinZero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (pos neg : List (PairVec ws)) (k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      PairQuadReads n q → (∀ x ∈ pos, PairReads n x) →
      (∀ x ∈ neg, PairReads n x) → PairReads n k →
      Safe n (assertPairQuadLinZero hws q pos neg k qConst cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, q, pos, neg, .cons km kf kr, qConst, cBias, hq, hpos, hneg, hk => by
    refine Safe.bind (assertMersQuadLinZero_safe (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨hq.1.1, hq.2.1⟩ | sqr a => cases a; exact hq.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos _ hy).1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg _ hy).1)
      hk.1) fun _ hm1 _ _ => ?_
    refine Safe.bind (assertFermQuadLinZero_safe (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨fun i hi => (hq.1.2.1 i hi).mono hm1, fun i hi => (hq.2.2.1 i hi).mono hm1⟩ | sqr a => cases a; exact fun i hi => (hq.2.1 i hi).mono hm1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact fun i hi => ((hpos _ hy).2.1 i hi).mono hm1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact fun i hi => ((hneg _ hy).2.1 i hi).mono hm1)
      (fun i hi => (hk.2.1 i hi).mono hm1)) fun _ hm2 _ _ => ?_
    have hm12 := le_trans hm1 hm2
    exact assertPairQuadLinZero_safe _ q.tail (pos.map pairTail) (neg.map pairTail) kr qConst cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨pairReads_mono hm12 hq.1.2.2, pairReads_mono hm12 hq.2.2.2⟩ | sqr a => cases a; exact pairReads_mono hm12 hq.2.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact pairReads_mono hm12 (hpos _ hy).2.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact pairReads_mono hm12 (hneg _ hy).2.2)
      (pairReads_mono hm12 hk.2.2)

private theorem forall2_map_left {α β γ : Type} {f : α → β} {R : β → γ → Prop} {xs : List α} {ys : List γ}
    (h : List.Forall₂ (fun x y => R (f x) y) xs ys) : List.Forall₂ R (xs.map f) ys := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem assertPairQuadLinZero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (pos neg : List (PairVec ws)) (k : PairVec ws) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ),
      PairQuadRepresents env q vq →
      List.Forall₂ (PairRepresents env) pos vpos →
      List.Forall₂ (PairRepresents env) neg vneg →
      PairRepresents env k vk →
      soundJudge env (assertPairQuadLinZero hws q pos neg k qConst cBias)
        (fun _ => ∀ m ∈ pairModList ws, (m : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, q, pos, neg, .cons km kf kr, qConst, cBias, vq, vk, vpos, vneg, hq, hpos, hneg, hk => by
    have hpm : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) (pos.map pairHeadM) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.1)
    have hnm : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) (neg.map pairHeadM) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.1)
    have hpf : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (pos.map pairHeadF) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.2.1)
    have hnf : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (neg.map pairHeadF) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.2.1)
    have hpt : List.Forall₂ (PairRepresents env) (pos.map pairTail) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.2.2)
    have hnt : List.Forall₂ (PairRepresents env) (neg.map pairTail) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.2.2)
    refine soundJudge.bind (assertMersQuadLinZero_sound env (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hpm hnm hk.1) fun _ hm => ?_
    refine soundJudge.bind (assertFermQuadLinZero_sound env (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
      hpf hnf hk.2.1) fun _ hf => ?_
    refine soundJudge.weaken (assertPairQuadLinZero_sound env _ q.tail (pos.map pairTail) (neg.map pairTail) kr qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
      hpt hnt hk.2.2) fun _ hrest m hmem => ?_
    simp only [pairModList, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · simpa [modVal] using hm
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertPairQuadLinZero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (pos neg : List (PairVec ws)) (k : PairVec ws) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ),
      PairQuadRepresents env.toEnvironment q vq →
      List.Forall₂ (PairRepresents env.toEnvironment) pos vpos →
      List.Forall₂ (PairRepresents env.toEnvironment) neg vneg →
      PairRepresents env.toEnvironment k vk →
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0 →
      completeJudge env (assertPairQuadLinZero hws q pos neg k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, q, pos, neg, .cons km kf kr, qConst, cBias, vq, vk, vpos, vneg, hq, hpos, hneg, hk, hzero => by
    have hpm : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) (pos.map pairHeadM) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.1)
    have hnm : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)]) (neg.map pairHeadM) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.1)
    have hpf : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (pos.map pairHeadF) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.2.1)
    have hnf : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (neg.map pairHeadF) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.2.1)
    have hpt : List.Forall₂ (PairRepresents env.toEnvironment) (pos.map pairTail) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.2.2)
    have hnt : List.Forall₂ (PairRepresents env.toEnvironment) (neg.map pairTail) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.2.2)
    refine completeJudge.bind (assertMersQuadLinZero_complete env (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hpm hnm hk.1 hzero) fun _ _ => ?_
    refine completeJudge.bind (assertFermQuadLinZero_complete env (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
      hpf hnf hk.2.1 hzero) fun _ _ => ?_
    exact assertPairQuadLinZero_complete env _ q.tail (pos.map pairTail) (neg.map pairTail) kr qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
      hpt hnt hk.2.2 hzero

inductive FermQuad : List ℕ → Type
  | empty {ws : List ℕ} : FermQuad ws
  | mul {ws : List ℕ} (a b : FermVec ws) : FermQuad ws
  | sqr {ws : List ℕ} (a : FermVec ws) : FermQuad ws

def FermQuad.kind {ws : List ℕ} : FermQuad ws → RnsQuadKind
  | .empty => .empty
  | .mul _ _ => .mul
  | .sqr _ => .sqr

def FermQuad.head {w : ℕ} {ws : List ℕ} : FermQuad (w :: ws) → Option (Word (w + 1) × Option (Word (w + 1)))
  | .empty => none
  | .mul a b => some (fermHead a, some (fermHead b))
  | .sqr a => some (fermHead a, none)

def FermQuad.tail {w : ℕ} {ws : List ℕ} : FermQuad (w :: ws) → FermQuad ws
  | .empty => .empty
  | .mul a b => .mul (fermTail a) (fermTail b)
  | .sqr a => .sqr (fermTail a)

def FermQuadAffine {ws : List ℕ} : FermQuad ws → Prop
  | .empty => True
  | .mul a b => FermAffine a ∧ FermAffine b
  | .sqr a => FermAffine a

def FermQuadReads (n : ℕ) {ws : List ℕ} : FermQuad ws → Prop
  | .empty => True
  | .mul a b => FermReads n a ∧ FermReads n b
  | .sqr a => FermReads n a

def FermQuadRepresents (env : Environment K) {ws : List ℕ} : FermQuad ws → ℤ → Prop
  | .empty, v => v = 0
  | .mul a b, v => ∃ va vb, FermRepresents env a va ∧ FermRepresents env b vb ∧ v = va * vb
  | .sqr a, v => ∃ va, FermRepresents env a va ∧ v = va * va

def assertFermVecQuadLinZero : {ws : List ℕ} → AllPos ws → FermQuad ws →
    List (FermVec ws) → List (FermVec ws) → FermVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, q, pos, neg, k, qConst, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertFermQuadLinZero hw q.head (pos.map fermHead) (neg.map fermHead) (fermHead k) qConst cBias
    assertFermVecQuadLinZero (fun u hu => hws u (List.mem_cons_of_mem w hu))
      q.tail (pos.map fermTail) (neg.map fermTail) (fermTail k) qConst cBias

def assertFermVecQuadLinZeroCost : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → Count
  | [], _, _, _, _, _ => Count.zero
  | w :: ws, qk, nPos, nNeg, qConst, cBias =>
    assertFermQuadLinZeroCost w qk nPos nNeg qConst cBias +
    assertFermVecQuadLinZeroCost ws qk nPos nNeg qConst cBias

def assertFermVecQuadLinZeroElab : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → ℕ
  | [], _, _, _, _, _ => 0
  | w :: ws, qk, nPos, nNeg, qConst, cBias =>
    assertFermQuadLinZeroElab w qk nPos nNeg qConst cBias +
    assertFermVecQuadLinZeroElab ws qk nPos nNeg qConst cBias

private theorem mersQuadKind_fermHead {w : ℕ} {ws : List ℕ} (q : FermQuad (w :: ws)) :
    mersQuadKind q.head = q.kind := by cases q <;> rfl

private theorem fermQuad_tail_kind {w : ℕ} {ws : List ℕ} (q : FermQuad (w :: ws)) :
    q.tail.kind = q.kind := by cases q <;> rfl

theorem assertFermVecQuadLinZero_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
    (pos neg : List (FermVec ws)) (k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertFermVecQuadLinZero hws q pos neg k qConst cBias)
      (assertFermVecQuadLinZeroCost ws q.kind pos.length neg.length qConst cBias)
  | [], _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, q, pos, neg, k, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertFermQuadLinZero_cost (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst cBias) fun _ =>
       assertFermVecQuadLinZero_cost _ q.tail (pos.map fermTail) (neg.map fermTail) (fermTail k) qConst cBias)
      (by simp [assertFermVecQuadLinZeroCost, mersQuadKind_fermHead, fermQuad_tail_kind])

theorem assertFermVecQuadLinZero_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
    (pos neg : List (FermVec ws)) (k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertFermVecQuadLinZero hws q pos neg k qConst cBias)
      (assertFermVecQuadLinZeroElab ws q.kind pos.length neg.length qConst cBias)
  | [], _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, hws, q, pos, neg, k, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertFermQuadLinZero_elab (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst cBias) fun _ =>
       assertFermVecQuadLinZero_elab _ q.tail (pos.map fermTail) (neg.map fermTail) (fermTail k) qConst cBias)
      (by simp [assertFermVecQuadLinZeroElab, mersQuadKind_fermHead, fermQuad_tail_kind])

theorem assertFermVecQuadLinZero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (pos neg : List (FermVec ws)) (k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → FermQuadAffine q) → (aff → ∀ x ∈ pos, FermAffine x) →
      (aff → ∀ x ∈ neg, FermAffine x) → (aff → FermAffine k) →
      Checked aff (assertFermVecQuadLinZero hws q pos neg k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, q, pos, neg, .cons kf kr, qConst, cBias, hq, hpos, hneg, hk => by
    refine Checked.bind (assertFermQuadLinZero_checked (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.1, (hq h).2.1⟩ | sqr a => cases a; exact (hq h).1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos h _ hy).1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg h _ hy).1)
      (fun h => (hk h).1)) fun _ _ => ?_
    exact assertFermVecQuadLinZero_checked _ q.tail (pos.map fermTail) (neg.map fermTail) kr qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.2, (hq h).2.2⟩ | sqr a => cases a; exact (hq h).2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos h _ hy).2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg h _ hy).2)
      (fun h => (hk h).2)

theorem assertFermVecQuadLinZero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (pos neg : List (FermVec ws)) (k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      FermQuadReads n q → (∀ x ∈ pos, FermReads n x) →
      (∀ x ∈ neg, FermReads n x) → FermReads n k →
      Safe n (assertFermVecQuadLinZero hws q pos neg k qConst cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, q, pos, neg, .cons kf kr, qConst, cBias, hq, hpos, hneg, hk => by
    refine Safe.bind (assertFermQuadLinZero_safe (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨hq.1.1, hq.2.1⟩ | sqr a => cases a; exact hq.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hpos _ hy).1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact (hneg _ hy).1)
      hk.1) fun _ hm1 _ _ => ?_
    exact assertFermVecQuadLinZero_safe _ q.tail (pos.map fermTail) (neg.map fermTail) kr qConst cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨fermReads_mono hm1 hq.1.2, fermReads_mono hm1 hq.2.2⟩ | sqr a => cases a; exact fermReads_mono hm1 hq.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact fermReads_mono hm1 (hpos _ hy).2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; cases y; exact fermReads_mono hm1 (hneg _ hy).2)
      (fermReads_mono hm1 hk.2)

theorem assertFermVecQuadLinZero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (pos neg : List (FermVec ws)) (k : FermVec ws) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ),
      FermQuadRepresents env q vq →
      List.Forall₂ (FermRepresents env) pos vpos →
      List.Forall₂ (FermRepresents env) neg vneg →
      FermRepresents env k vk →
      soundJudge env (assertFermVecQuadLinZero hws q pos neg k qConst cBias)
        (fun _ => ∀ m ∈ fermModList ws, (m : ℤ) ∣ (vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, q, pos, neg, .cons kf kr, qConst, cBias, vq, vk, vpos, vneg, hq, hpos, hneg, hk => by
    have hpf : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (pos.map fermHead) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.1)
    have hnf : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (neg.map fermHead) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.1)
    have hpt : List.Forall₂ (FermRepresents env) (pos.map fermTail) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.2)
    have hnt : List.Forall₂ (FermRepresents env) (neg.map fermTail) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.2)
    refine soundJudge.bind (assertFermQuadLinZero_sound env (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hpf hnf hk.1) fun _ hf => ?_
    refine soundJudge.weaken (assertFermVecQuadLinZero_sound env _ q.tail (pos.map fermTail) (neg.map fermTail) kr qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2, hb.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2, rfl⟩)
      hpt hnt hk.2) fun _ hrest m hmem => ?_
    simp only [fermModList, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertFermVecQuadLinZero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (pos neg : List (FermVec ws)) (k : FermVec ws) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ),
      FermQuadRepresents env.toEnvironment q vq →
      List.Forall₂ (FermRepresents env.toEnvironment) pos vpos →
      List.Forall₂ (FermRepresents env.toEnvironment) neg vneg →
      FermRepresents env.toEnvironment k vk →
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0 →
      completeJudge env (assertFermVecQuadLinZero hws q pos neg k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, q, pos, neg, .cons kf kr, qConst, cBias, vq, vk, vpos, vneg, hq, hpos, hneg, hk, hzero => by
    have hpf : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (pos.map fermHead) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.1)
    have hnf : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)]) (neg.map fermHead) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.1)
    have hpt : List.Forall₂ (FermRepresents env.toEnvironment) (pos.map fermTail) vpos :=
      forall2_map_left (hpos.imp fun {x _} h => by cases x; exact h.2)
    have hnt : List.Forall₂ (FermRepresents env.toEnvironment) (neg.map fermTail) vneg :=
      forall2_map_left (hneg.imp fun {x _} h => by cases x; exact h.2)
    refine completeJudge.bind (assertFermQuadLinZero_complete env (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hpf hnf hk.1 hzero) fun _ _ => ?_
    exact assertFermVecQuadLinZero_complete env _ q.tail (pos.map fermTail) (neg.map fermTail) kr qConst cBias vq vk vpos vneg
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2, hb.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2, rfl⟩)
      hpt hnt hk.2 hzero

/-! ### Top-Level `rnsAssertQuadLinZero` -/

def RnsQuad.toPair : RnsQuad → PairQuad pairWs
  | .empty => .empty
  | .mul a b => .mul a.pairs b.pairs
  | .sqr a => .sqr a.pairs

def RnsQuad.toFerm : RnsQuad → FermQuad fermWs
  | .empty => .empty
  | .mul a b => .mul a.ferms b.ferms
  | .sqr a => .sqr a.ferms

/-- Assert `quad + Σ pos - Σ neg - qConst * k + cBias ≡ 0 (mod rnsLcm)` across all 27 moduli. -/
def rnsAssertQuadLinZero (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2Rows q
  let qNeg := negModConst .pow2 pow2W qConst
  let p2rows := qrows ++ pos.map (·.p2) ++ neg.map (fun x => notWord x.p2) ++ nafPow2Rows qNeg k.p2
  assertZeroModRows .pow2 pow2W_pos p2rows (nafPow2Bias pow2W qNeg - (neg.length : ℤ) - cBias)
  assertPairQuadLinZero pairWs_pos q.toPair (pos.map (·.pairs)) (neg.map (·.pairs)) k.pairs qConst cBias
  assertFermVecQuadLinZero fermWs_pos q.toFerm (pos.map (·.ferms)) (neg.map (·.ferms)) k.ferms qConst cBias

def rnsAssertQuadLinZeroCost (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pow2W qConst
  let nP2 := quadPow2RowCount qk + nPos + nNeg + nafPow2RowCount pow2W qNeg
  ⟨quadPow2Ands qk, quadPow2Ands qk⟩ +
  assertZeroModRowsCost .pow2 pow2W nP2 (nafPow2Bias pow2W qNeg - (nNeg : ℤ) - cBias) +
  assertPairQuadLinZeroCost pairWs qk nPos nNeg qConst cBias +
  assertFermVecQuadLinZeroCost fermWs qk nPos nNeg qConst cBias

def rnsAssertQuadLinZeroElab (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pow2W qConst
  let nP2 := quadPow2RowCount qk + nPos + nNeg + nafPow2RowCount pow2W qNeg
  quadPow2Ands qk +
  assertZeroModRowsElab .pow2 pow2W nP2 (nafPow2Bias pow2W qNeg - (nNeg : ℤ) - cBias) +
  assertPairQuadLinZeroElab pairWs qk nPos nNeg qConst cBias +
  assertFermVecQuadLinZeroElab fermWs qk nPos nNeg qConst cBias

private theorem rnsQuad_toPair_kind (q : RnsQuad) : q.toPair.kind = q.kind := by cases q <;> rfl
private theorem rnsQuad_toFerm_kind (q : RnsQuad) : q.toFerm.kind = q.kind := by cases q <;> rfl

theorem rnsAssertQuadLinZero_cost (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinZero q pos neg k qConst cBias)
      (rnsAssertQuadLinZeroCost q.kind pos.length neg.length qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2Rows_cost q) (quadPow2Rows_output_len q) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pow2W (quadPow2RowCount q.kind + pos.length + neg.length + nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst)) (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) - (neg.length : ℤ) - cBias)) (assertZeroModRows_cost .pow2 pow2W_pos _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     CostIs.bind (assertPairQuadLinZero_cost pairWs_pos q.toPair _ _ _ qConst cBias) fun _ =>
     assertFermVecQuadLinZero_cost fermWs_pos q.toFerm _ _ _ qConst cBias)
    (by simp [rnsAssertQuadLinZeroCost, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, count_add_assoc, add_assoc])

theorem rnsAssertQuadLinZero_elab (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinZero q pos neg k qConst cBias)
      (rnsAssertQuadLinZeroElab q.kind pos.length neg.length qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2Rows_elab q) (quadPow2Rows_output_len q) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pow2W (quadPow2RowCount q.kind + pos.length + neg.length + nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst)) (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) - (neg.length : ℤ) - cBias)) (assertZeroModRows_elab .pow2 pow2W_pos _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     ElabSpec.bind (assertPairQuadLinZero_elab pairWs_pos q.toPair _ _ _ qConst cBias) fun _ =>
     assertFermVecQuadLinZero_elab fermWs_pos q.toFerm _ _ _ qConst cBias)
    (by simp [rnsAssertQuadLinZeroElab, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, count_add_assoc, add_assoc])

theorem rnsAssertQuadLinZero_checked {aff : Prop} (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias : ℤ)
    (hq : aff → RnsQuadAffine q) (hpos : aff → ∀ x ∈ pos, RnsAffine x)
    (hneg : aff → ∀ x ∈ neg, RnsAffine x) (hk : aff → RnsAffine k) :
    Checked aff (rnsAssertQuadLinZero q pos neg k qConst cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2Rows_checked hq) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 pow2W_pos _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hqr h x hx
    · exact (hpos h y hy).1
    · exact affine_notWord (hneg h y hy).1
    · exact affine_nafPow2Rows _ (hk h).1 x hx
  · refine Checked.bind (assertPairQuadLinZero_checked pairWs_pos q.toPair _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => exact (hq h).2.1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hpos h y hy).2.1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hneg h y hy).2.1)
      (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinZero_checked fermWs_pos q.toFerm _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => exact (hq h).2.2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hpos h y hy).2.2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hneg h y hy).2.2)
      (fun h => (hk h).2.2)

theorem rnsAssertQuadLinZero_safe {n : ℕ} (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias : ℤ)
    (hq : RnsQuadReads n q) (hpos : ∀ x ∈ pos, RnsReads n x)
    (hneg : ∀ x ∈ neg, RnsReads n x) (hk : RnsReads n k) :
    Safe n (rnsAssertQuadLinZero q pos neg k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2Rows_safe hq) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 pow2W_pos _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hqr x hx
    · exact fun i hi => ((hpos y hy).1 i hi).mono hm1
    · exact reads_notWord (fun i hi => ((hneg y hy).1 i hi).mono hm1)
    · exact reads_nafPow2Rows _ (fun i hi => (hk.1 i hi).mono hm1) x hx
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinZero_safe pairWs_pos q.toPair _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨pairReads_mono hm12 hq.1.2.1, pairReads_mono hm12 hq.2.2.1⟩ | sqr a => exact pairReads_mono hm12 hq.2.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact pairReads_mono hm12 (hpos y hy).2.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact pairReads_mono hm12 (hneg y hy).2.1)
      (pairReads_mono hm12 hk.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinZero_safe fermWs_pos q.toFerm _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨fermReads_mono hm123 hq.1.2.2, fermReads_mono hm123 hq.2.2.2⟩ | sqr a => exact fermReads_mono hm123 hq.2.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact fermReads_mono hm123 (hpos y hy).2.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact fermReads_mono hm123 (hneg y hy).2.2)
      (fermReads_mono hm123 hk.2.2)

private theorem pow2_quad_lin_congr (env : Environment K)
    {qrows : List (Word pow2W)} {pos neg : List RnsVal} {k : RnsVal}
    {qConst : ℕ} {cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hp : List.Forall₂ (RnsRepresents env) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env) neg vneg)
    (hk : RnsRepresents env k vk) :
    listWordSum env (qrows ++ pos.map (·.p2) ++ neg.map (fun x => notWord x.p2) ++
        nafPow2Rows (negModConst .pow2 pow2W qConst) k.p2) - (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) - (neg.length : ℤ) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_pos_mod .pow2 env (pos.map (·.p2)) vpos
    (forall2_map_left (hp.imp fun {_ _} h => h.1))
  have hneg_map : neg.map (fun x => notWord x.p2) = (neg.map (·.p2)).map notWord := by
    rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (·.p2)) vneg
    (forall2_map_left (hn.imp fun {_ _} h => h.1))
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pow2W qConst) k.p2).trans
    ((negModConst_mod .pow2 pow2W_pos qConst).mul hk.1)
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring

/-- Soundness of `rnsAssertQuadLinZero`: proves divisibility by every modulus in `rnsModList`,
    and hence exact equality `= 0` in `ℤ` whenever `2 * |target| < rnsLcm` (e.g. `|target| < 2^517`). -/
theorem rnsAssertQuadLinZero_sound (env : Environment K) (q : RnsQuad)
    (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : RnsQuadRepresents env q vq)
    (hp : List.Forall₂ (RnsRepresents env) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env) neg vneg)
    (hk : RnsRepresents env k vk)
    (habs : 2 * |vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias| < (rnsLimit : ℤ)) :
    soundJudge env (rnsAssertQuadLinZero q pos neg k qConst cBias)
      (fun _ => vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) := by
  refine soundJudge.bind (quadPow2Rows_sound env hq) fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env pow2W_pos _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinZero_sound env pairWs_pos q.toPair _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.1))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.1)) hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos q.toFerm _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.2))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.2)) hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique _ habs
  intro m hmem
  simp only [rnsModList, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_quad_lin_congr env hqr hp hn hk).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinZero_complete (env : ProverEnvironment K) (q : RnsQuad)
    (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : RnsQuadRepresents env.toEnvironment q vq)
    (hp : List.Forall₂ (RnsRepresents env.toEnvironment) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env.toEnvironment) neg vneg)
    (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertQuadLinZero q pos neg k qConst cBias) (fun _ => True) := by
  refine completeJudge.bind (quadPow2Rows_complete env hq) fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env pow2W_pos _ _ (by
    have hcon := pow2_quad_lin_congr env.toEnvironment (qConst := qConst) (cBias := cBias) hqr hp hn hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinZero_complete env pairWs_pos q.toPair _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.1))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.1)) hk.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos q.toFerm _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.2))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.2)) hk.2.2 hzero


/-! ### `rnsAssertQuadLinNeg2CZero`: `quad - qConst * k - c1 * x1 - c2 * x2 + cBias ≡ 0 (mod rnsLcm)` -/

def assertMersQuadLinNeg2CZero {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w)))
    (k x1 x2 : Word w) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← match q with
    | none => pure []
    | some (a, some b) => mulMersRowsOpt a b
    | some (a, none) => xorSqrMersRows hw a
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  let rows := qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2
  assertScaled hw (negModConst .mers w qConst) k rows (qBias - cBias)

private def scalePlainCost (w c n : ℕ) (bias : ℤ) := assertScaledFCost w c n 0 bias
private def scalePlainElab (w c n : ℕ) (_bias : ℤ) := assertScaledFElab w c n 0

private theorem scalePlain_cost {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) :
    CostIs (assertScaledF hw c k rs [] bias) (scalePlainCost w c rs.length bias) :=
  assertScaledF_cost hw c k rs [] bias

private theorem scalePlain_elab {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) :
    ElabSpec (assertScaledF hw c k rs [] bias) (scalePlainElab w c rs.length bias) :=
  assertScaledF_elab hw c k rs [] bias

private theorem scalePlain_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) (k : Word (w+1))
    (rs : List (Word w)) (bias : ℤ) :
    soundJudge env (assertScaledF hw c k rs [] bias) (fun _ =>
      (modVal .ferm w : ℤ) ∣ (listWordSum env (rs ++ nafFermRows c k) - bias)) := by
  simpa [wireListVal] using assertScaledF_sound env hw c k rs [] bias

private theorem scalePlain_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (c : ℕ) (k : Word (w+1)) (rs : List (Word w)) (bias : ℤ)
    (hd : (modVal .ferm w : ℤ) ∣ (listWordSum env.toEnvironment (rs ++ nafFermRows c k) - bias)) :
    completeJudge env (assertScaledF hw c k rs [] bias) (fun _ => True) :=
  assertScaledF_complete env hw c k rs [] bias (by simpa [wireListVal] using hd)

def separateFermQuadLinNeg2CZero {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← match q with
    | none => pure []
    | some (a, some b) => signedMulFermRows a b
    | some (a, none) => signedSqrFermRows hw a
  let qBias : ℤ := match q with
    | none => 0
    | some (_, some _) => signedMulFermBias w
    | some (_, none) => signedSqrFermBias w
  let qNeg := negModConst .ferm w qConst
  let c1Neg := negModConst .ferm w c1
  let c2Neg := negModConst .ferm w c2
  let rows := qrows ++ nafFermRows c1Neg x1 ++ nafFermRows c2Neg x2
  let bias := qBias + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias
  assertScaledF hw qNeg k rows [] bias

def assertMersQuadLinNeg2CZeroCost (w : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let nRows := quadMersRowCount w qk +
    nafMersRowCount w (negModConst .mers w c1) +
    nafMersRowCount w (negModConst .mers w c2)
  ⟨quadMersAnds w qk, quadMersAnds w qk⟩ + assertScaledCost w (negModConst .mers w qConst) nRows (quadMersBias w qk - cBias)

def assertMersQuadLinNeg2CZeroElab (w : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let nRows := quadMersRowCount w qk +
    nafMersRowCount w (negModConst .mers w c1) +
    nafMersRowCount w (negModConst .mers w c2)
  quadMersAnds w qk + assertScaledElab w (negModConst .mers w qConst) nRows (quadMersBias w qk - cBias)

def separateFermQuadLinNeg2CZeroCost (w : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .ferm w qConst
  let c1Neg := negModConst .ferm w c1
  let c2Neg := negModConst .ferm w c2
  let nRows := quadFermRowCount w qk +
    nafFermRowCount w c1Neg + nafFermRowCount w c2Neg
  let bias := quadFermBias w qk +
    nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias
  ⟨quadFermAnds w qk, quadFermAnds w qk⟩ + scalePlainCost w qNeg nRows bias

def separateFermQuadLinNeg2CZeroElab (w : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .ferm w qConst
  let c1Neg := negModConst .ferm w c1
  let c2Neg := negModConst .ferm w c2
  let nRows := quadFermRowCount w qk +
    nafFermRowCount w c1Neg + nafFermRowCount w c2Neg
  let bias := quadFermBias w qk +
    nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias
  quadFermAnds w qk + scalePlainElab w qNeg nRows bias

theorem assertMersQuadLinNeg2CZero_cost {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (k x1 x2 : Word w) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (assertMersQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (assertMersQuadLinNeg2CZeroCost w (mersQuadKind q) qConst c1 c2 cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · refine costIs_eq (costIs_bind_pred (CostIs.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql =>
      costIs_eq (c₂ := assertScaledCost w (negModConst .mers w qConst) (0 + nafMersRowCount w (negModConst .mers w c1) + nafMersRowCount w (negModConst .mers w c2)) (0 - cBias)) (assertScaled_cost hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinNeg2CZeroCost, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias, Count.zero, count_zero_add, count_add_assoc]
  · refine costIs_eq (costIs_bind_pred (xorSqrMersRows_cost hw a) (xorSqrMersRows_output_len hw a) fun qrows hql =>
      costIs_eq (c₂ := assertScaledCost w (negModConst .mers w qConst) (xorSqrMersRowCount w + nafMersRowCount w (negModConst .mers w c1) + nafMersRowCount w (negModConst .mers w c2)) (0 - cBias)) (assertScaled_cost hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinNeg2CZeroCost, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]
  · refine costIs_eq (costIs_bind_pred (mulMersRowsOpt_cost a b) (mulMersRowsOpt_output_len a b) fun qrows hql =>
      costIs_eq (c₂ := assertScaledCost w (negModConst .mers w qConst) (mulMersRowCountOpt w + nafMersRowCount w (negModConst .mers w c1) + nafMersRowCount w (negModConst .mers w c2)) (-mulMersBiasOpt w - cBias)) (assertScaled_cost hw (negModConst .mers w qConst) k _ (-mulMersBiasOpt w - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinNeg2CZeroCost, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]

theorem assertMersQuadLinNeg2CZero_elab {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (k x1 x2 : Word w) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (assertMersQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (assertMersQuadLinNeg2CZeroElab w (mersQuadKind q) qConst c1 c2 cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · refine ElabSpec.eq (elabSpec_bind_pred (ElabSpec.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql =>
      ElabSpec.eq (l₂ := assertScaledElab w (negModConst .mers w qConst) (0 + nafMersRowCount w (negModConst .mers w c1) + nafMersRowCount w (negModConst .mers w c2)) (0 - cBias)) (assertScaled_elab hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinNeg2CZeroElab, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias, add_assoc]
  · refine ElabSpec.eq (elabSpec_bind_pred (xorSqrMersRows_elab hw a) (xorSqrMersRows_output_len hw a) fun qrows hql =>
      ElabSpec.eq (l₂ := assertScaledElab w (negModConst .mers w qConst) (xorSqrMersRowCount w + nafMersRowCount w (negModConst .mers w c1) + nafMersRowCount w (negModConst .mers w c2)) (0 - cBias)) (assertScaled_elab hw (negModConst .mers w qConst) k _ (0 - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinNeg2CZeroElab, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]
  · refine ElabSpec.eq (elabSpec_bind_pred (mulMersRowsOpt_elab a b) (mulMersRowsOpt_output_len a b) fun qrows hql =>
      ElabSpec.eq (l₂ := assertScaledElab w (negModConst .mers w qConst) (mulMersRowCountOpt w + nafMersRowCount w (negModConst .mers w c1) + nafMersRowCount w (negModConst .mers w c2)) (-mulMersBiasOpt w - cBias)) (assertScaled_elab hw (negModConst .mers w qConst) k _ (-mulMersBiasOpt w - cBias)) (by simp [hql, nafMersRows_len, add_assoc])) ?_
    simp [assertMersQuadLinNeg2CZeroElab, mersQuadKind, quadMersRowCount, quadMersAnds, quadMersBias]

theorem separateFermQuadLinNeg2CZero_cost {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (separateFermQuadLinNeg2CZeroCost w (mersQuadKind q) qConst c1 c2 cBias) := by
  let qNeg := negModConst .ferm w qConst
  let c1Neg := negModConst .ferm w c1
  let c2Neg := negModConst .ferm w c2
  rcases q with _ | ⟨a, _ | b⟩
  · refine costIs_eq (costIs_bind_pred (CostIs.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql =>
      costIs_eq (c₂ := scalePlainCost w qNeg (0 + nafFermRowCount w c1Neg + nafFermRowCount w c2Neg)
        (0 + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias))
        (scalePlain_cost hw qNeg k _ _)
        (by congr 1; simp only [qNeg, c1Neg, c2Neg, List.length_append, hql, nafFermRows_len])) ?_
    simp [separateFermQuadLinNeg2CZeroCost, qNeg, c1Neg, c2Neg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias,
      Count.zero, count_zero_add, count_add_assoc]
  · refine costIs_eq (costIs_bind_pred (signedSqrFermRows_cost hw a) (signedSqrFermRows_output_len hw a) fun qrows hql =>
      costIs_eq (c₂ := scalePlainCost w qNeg (signedSqrFermRowCount w + nafFermRowCount w c1Neg + nafFermRowCount w c2Neg)
        (signedSqrFermBias w + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias))
        (scalePlain_cost hw qNeg k _ _)
        (by congr 1; simp only [qNeg, c1Neg, c2Neg, List.length_append, hql, nafFermRows_len])) ?_
    simp [separateFermQuadLinNeg2CZeroCost, qNeg, c1Neg, c2Neg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]
  · refine costIs_eq (costIs_bind_pred (signedMulFermRows_cost a b) (signedMulFermRows_output_len a b) fun qrows hql =>
      costIs_eq (c₂ := scalePlainCost w qNeg (signedMulFermRowCount w + nafFermRowCount w c1Neg + nafFermRowCount w c2Neg)
        (signedMulFermBias w + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias))
        (scalePlain_cost hw qNeg k _ _)
        (by congr 1; simp only [qNeg, c1Neg, c2Neg, List.length_append, hql, nafFermRows_len])) ?_
    simp [separateFermQuadLinNeg2CZeroCost, qNeg, c1Neg, c2Neg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]

theorem separateFermQuadLinNeg2CZero_elab {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (separateFermQuadLinNeg2CZeroElab w (mersQuadKind q) qConst c1 c2 cBias) := by
  let qNeg := negModConst .ferm w qConst
  let c1Neg := negModConst .ferm w c1
  let c2Neg := negModConst .ferm w c2
  rcases q with _ | ⟨a, _ | b⟩
  · refine ElabSpec.eq (elabSpec_bind_pred (ElabSpec.pure ([] : List (Word w))) (fun _ => rfl) fun qrows hql =>
      ElabSpec.eq (l₂ := scalePlainElab w qNeg (0 + nafFermRowCount w c1Neg + nafFermRowCount w c2Neg)
        (0 + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias))
        (scalePlain_elab hw qNeg k _ _)
        (by congr 1; simp only [qNeg, c1Neg, c2Neg, List.length_append, hql, nafFermRows_len])) ?_
    simp [separateFermQuadLinNeg2CZeroElab, qNeg, c1Neg, c2Neg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias, add_assoc]
  · refine ElabSpec.eq (elabSpec_bind_pred (signedSqrFermRows_elab hw a) (signedSqrFermRows_output_len hw a) fun qrows hql =>
      ElabSpec.eq (l₂ := scalePlainElab w qNeg (signedSqrFermRowCount w + nafFermRowCount w c1Neg + nafFermRowCount w c2Neg)
        (signedSqrFermBias w + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias))
        (scalePlain_elab hw qNeg k _ _)
        (by congr 1; simp only [qNeg, c1Neg, c2Neg, List.length_append, hql, nafFermRows_len])) ?_
    simp [separateFermQuadLinNeg2CZeroElab, qNeg, c1Neg, c2Neg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]
  · refine ElabSpec.eq (elabSpec_bind_pred (signedMulFermRows_elab a b) (signedMulFermRows_output_len a b) fun qrows hql =>
      ElabSpec.eq (l₂ := scalePlainElab w qNeg (signedMulFermRowCount w + nafFermRowCount w c1Neg + nafFermRowCount w c2Neg)
        (signedMulFermBias w + nafFermBias w qNeg + nafFermBias w c1Neg + nafFermBias w c2Neg - cBias))
        (scalePlain_elab hw qNeg k _ _)
        (by congr 1; simp only [qNeg, c1Neg, c2Neg, List.length_append, hql, nafFermRows_len])) ?_
    simp [separateFermQuadLinNeg2CZeroElab, qNeg, c1Neg, c2Neg, mersQuadKind, quadFermRowCount, quadFermAnds, quadFermBias]

theorem assertMersQuadLinNeg2CZero_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (k x1 x2 : Word w) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : aff → match q with | none => True | some (a, some b) => GF2Core.AffineW a ∧ GF2Core.AffineW b | some (a, none) => GF2Core.AffineW a)
    (hk : aff → GF2Core.AffineW k) (hx1 : aff → GF2Core.AffineW x1) (hx2 : aff → GF2Core.AffineW x2) :
    Checked aff (assertMersQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (qrows : List (Word w)), (aff → ∀ x ∈ qrows, GF2Core.AffineW x) →
      Checked aff (assertScaled hw (negModConst .mers w qConst) k (qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2) (qBias - cBias)) (fun _ => True) := by
    intro qrows hqr
    refine assertScaled_checked hw (negModConst .mers w qConst) k _ (qBias - cBias) hk fun h x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx)
    · exact hqr h x hx
    · exact affine_nafMersRows _ (hx1 h) x hx
    · exact affine_nafMersRows _ (hx2 h) x hx
  rcases q with _ | ⟨a, _ | b⟩
  · exact Checked.bind (Checked.pure _ fun _ _ hx => by cases hx) fun _ hqr => htail _ hqr
  · exact Checked.bind (xorSqrMersRows_checked hw a hq) fun _ hqr => htail _ (fun h => (hqr h).2)
  · exact Checked.bind (mulMersRowsOpt_checked a b (fun h => (hq h).1) (fun h => (hq h).2)) fun _ hqr => htail _ (fun h => (hqr h).2)

theorem assertMersQuadLinNeg2CZero_safe {n w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (k x1 x2 : Word w) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : match q with | none => True | some (a, some b) => ReadsW n a ∧ ReadsW n b | some (a, none) => ReadsW n a)
    (hk : ReadsW n k) (hx1 : ReadsW n x1) (hx2 : ReadsW n x2) :
    Safe n (assertMersQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (m : ℕ), n ≤ m → ∀ (qrows : List (Word w)), (∀ x ∈ qrows, ReadsW m x) →
      Safe m (assertScaled hw (negModConst .mers w qConst) k (qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2) (qBias - cBias)) (fun _ _ => True) := by
    intro m hm qrows hqr
    refine assertScaled_safe hw (negModConst .mers w qConst) k _ (qBias - cBias) (fun i hi => (hk i hi).mono hm) fun x hx => ?_
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx)
    · exact hqr x hx
    · exact reads_nafMersRows _ (fun i hi => (hx1 i hi).mono hm) x hx
    · exact reads_nafMersRows _ (fun i hi => (hx2 i hi).mono hm) x hx
  rcases q with _ | ⟨a, _ | b⟩
  · exact Safe.bind (Safe.pure _ fun _ _ _ hx => by cases hx) fun _ hm _ hqr => htail _ hm _ hqr
  · exact Safe.bind (xorSqrMersRows_safe hw a hq) fun _ hm _ hqr => htail _ hm _ hqr.2
  · exact Safe.bind (mulMersRowsOpt_safe a b hq.1 hq.2) fun _ hm _ hqr => htail _ hm _ hqr.2

theorem separateFermQuadLinNeg2CZero_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : aff → match q with | none => True | some (a, some b) => GF2Core.AffineW a ∧ GF2Core.AffineW b | some (a, none) => GF2Core.AffineW a)
    (hk : aff → GF2Core.AffineW k) (hx1 : aff → GF2Core.AffineW x1) (hx2 : aff → GF2Core.AffineW x2) :
    Checked aff (separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  have htail : ∀ (qrows : List (Word w)) (bias : ℤ), (aff → ∀ x ∈ qrows, GF2Core.AffineW x) →
      Checked aff (assertScaledF hw (negModConst .ferm w qConst) k (qrows ++ nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] bias) (fun _ => True) := by
    intro qrows bias hqr
    refine assertScaledF_checked hw (negModConst .ferm w qConst) k _ [] bias hk (fun h x hx => ?_) (by simp)
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx)
    · exact hqr h x hx
    · exact affine_nafFermRows _ (hx1 h) x hx
    · exact affine_nafFermRows _ (hx2 h) x hx
  rcases q with _ | ⟨a, _ | b⟩
  · exact Checked.bind (Checked.pure _ fun _ _ hx => by cases hx) fun _ hqr => htail _ _ hqr
  · exact Checked.bind (signedSqrFermRows_checked hw a hq) fun _ hqr => htail _ _ (fun h => (hqr h).2)
  · exact Checked.bind (signedMulFermRows_checked a b (fun h => (hq h).1) (fun h => (hq h).2)) fun _ hqr => htail _ _ (fun h => (hqr h).2)

theorem separateFermQuadLinNeg2CZero_safe {n w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : match q with | none => True | some (a, some b) => ReadsW n a ∧ ReadsW n b | some (a, none) => ReadsW n a)
    (hk : ReadsW n k) (hx1 : ReadsW n x1) (hx2 : ReadsW n x2) :
    Safe n (separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  have htail : ∀ (m : ℕ), n ≤ m → ∀ (qrows : List (Word w)) (bias : ℤ), (∀ x ∈ qrows, ReadsW m x) →
      Safe m (assertScaledF hw (negModConst .ferm w qConst) k (qrows ++ nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] bias) (fun _ _ => True) := by
    intro m hm qrows bias hqr
    refine assertScaledF_safe hw (negModConst .ferm w qConst) k _ [] bias (fun i hi => (hk i hi).mono hm) (fun x hx => ?_) (by simp)
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx)
    · exact hqr x hx
    · exact reads_nafFermRows _ (fun i hi => (hx1 i hi).mono hm) x hx
    · exact reads_nafFermRows _ (fun i hi => (hx2 i hi).mono hm) x hx
  rcases q with _ | ⟨a, _ | b⟩
  · exact Safe.bind (Safe.pure _ fun _ _ _ hx => by cases hx) fun _ hm _ hqr => htail _ hm _ _ hqr
  · exact Safe.bind (signedSqrFermRows_safe hw a hq) fun _ hm _ hqr => htail _ hm _ _ hqr.2
  · exact Safe.bind (signedMulFermRows_safe a b hq.1 hq.2) fun _ hm _ hqr => htail _ hm _ _ hqr.2

private theorem mers_quad_lin_neg2c_congr (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {qrows : List (Word w)} {k x1 x2 : Word w} {qConst c1 c2 : ℕ} {qBias cBias vq vk vx1 vx2 : ℤ}
    (hq : listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .mers w : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env (qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2 ++ nafMersRows (negModConst .mers w qConst) k) - (qBias - cBias) ≡
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum_append]
  have hcm0 := (listWordSum_nafMersRows env hw (negModConst .mers w qConst) k).trans
    ((negModConst_mod .mers hw qConst).mul hk)
  have hcm1 := (listWordSum_nafMersRows env hw (negModConst .mers w c1) x1).trans
    ((negModConst_mod .mers hw c1).mul hx1)
  have hcm2 := (listWordSum_nafMersRows env hw (negModConst .mers w c2) x2).trans
    ((negModConst_mod .mers hw c2).mul hx2)
  have h1 := (((hq.add hcm1).add hcm2).add hcm0).sub_right (qBias - cBias)
  convert h1 using 1 <;> ring

private theorem ferm_quad_lin_neg2c_congr (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {qrows : List (Word w)} {k x1 x2 : Word (w + 1)}
    {qConst c1 c2 : ℕ} {qBias cBias vq vk vx1 vx2 : ℤ}
    (hq : listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (qrows ++ nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2 ++ nafFermRows (negModConst .ferm w qConst) k) -
      (qBias + nafFermBias w (negModConst .ferm w qConst) +
        nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias) ≡
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [listWordSum_append]
  have hcm0 := (listWordSum_nafFermRows env hw (negModConst .ferm w qConst) k).trans
    (((negModConst_mod .ferm hw qConst).mul hk).add_right (nafFermBias w (negModConst .ferm w qConst)))
  have hcm1 := (listWordSum_nafFermRows env hw (negModConst .ferm w c1) x1).trans
    (((negModConst_mod .ferm hw c1).mul hx1).add_right (nafFermBias w (negModConst .ferm w c1)))
  have hcm2 := (listWordSum_nafFermRows env hw (negModConst .ferm w c2) x2).trans
    (((negModConst_mod .ferm hw c2).mul hx2).add_right (nafFermBias w (negModConst .ferm w c2)))
  have h1 := (((hq.add hcm1).add hcm2).add hcm0).sub_right
    (qBias + nafFermBias w (negModConst .ferm w qConst) +
      nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)
  convert h1 using 1; ring

theorem assertMersQuadLinNeg2CZero_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (k x1 x2 : Word w)
    (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧
          (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * va)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .mers w : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .mers w : ℤ)]) :
    soundJudge env (assertMersQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (fun _ => (modVal .mers w : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (qrows : List (Word w)), listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .mers w : ℤ)] →
      soundJudge env (assertScaled hw (negModConst .mers w qConst) k (qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2) (qBias - cBias))
        (fun _ => (modVal .mers w : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
    intro qrows hqr
    refine soundJudge.weaken (assertScaled_sound env hw (negModConst .mers w qConst) k _ (qBias - cBias)) fun _ hdvd => ?_
    have h0 : listWordSum env (qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2 ++ nafMersRows (negModConst .mers w qConst) k) - (qBias - cBias) ≡
        0 [ZMOD (modVal .mers w : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdvd
    exact Int.modEq_zero_iff_dvd.mp ((mers_quad_lin_neg2c_congr env hw hqr hk hx1 hx2).symm.trans h0)
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact soundJudge.bind (soundJudge.pure _ (by simp [listWordSum, qBias])) fun _ hqr => htail _ hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact soundJudge.bind (xorSqrMersRows_sound env hw a) fun _ ⟨_, hqr⟩ => htail _ (by simpa [qBias] using hqr.trans (ha.mul ha))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact soundJudge.bind (mulMersRowsOpt_sound env a b) fun _ ⟨_, hqr⟩ =>
      htail _ (by
        have h' := (hqr.trans (ha.mul hb)).add_right (-mulMersBiasOpt w)
        simpa [qBias, add_assoc] using h')

theorem assertMersQuadLinNeg2CZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word w × Option (Word w))) (k x1 x2 : Word w)
    (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧
          (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)] ∧ vq = va * va)
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)])
    (hx1 : (wordVal env.toEnvironment x1 : ℤ) ≡ vx1 [ZMOD (modVal .mers w : ℤ)])
    (hx2 : (wordVal env.toEnvironment x2 : ℤ) ≡ vx2 [ZMOD (modVal .mers w : ℤ)])
    (hzero : vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (assertMersQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  let qBias : ℤ := match q with | some (_, some _) => -mulMersBiasOpt w | _ => 0
  have htail : ∀ (qrows : List (Word w)), listWordSum env.toEnvironment qrows ≡ vq + qBias [ZMOD (modVal .mers w : ℤ)] →
      completeJudge env (assertScaled hw (negModConst .mers w qConst) k (qrows ++ nafMersRows (negModConst .mers w c1) x1 ++ nafMersRows (negModConst .mers w c2) x2) (qBias - cBias)) (fun _ => True) := by
    intro qrows hqr
    apply assertScaled_complete env hw (negModConst .mers w qConst) k _ (qBias - cBias)
    have hcon := mers_quad_lin_neg2c_congr env.toEnvironment hw (qConst := qConst) (c1 := c1) (c2 := c2) (cBias := cBias) hqr hk hx1 hx2
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact completeJudge.bind (completeJudge.pure _ (by simp [listWordSum, qBias])) fun _ hqr => htail _ hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact completeJudge.bind (xorSqrMersRows_complete env hw a) fun _ ⟨_, hqr⟩ => htail _ (by simpa [qBias] using hqr.trans (ha.mul ha))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact completeJudge.bind (mulMersRowsOpt_complete env a b) fun _ ⟨_, hqr⟩ =>
      htail _ (by
        have h' := (hqr.trans (ha.mul hb)).add_right (-mulMersBiasOpt w)
        simpa [qBias, add_assoc] using h')

theorem separateFermQuadLinNeg2CZero_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
  have htail : ∀ (qrows : List (Word w)) (qBias : ℤ),
      listWordSum env qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)] →
      soundJudge env (assertScaledF hw (negModConst .ferm w qConst) k (qrows ++ nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) []
        (qBias + nafFermBias w (negModConst .ferm w qConst) +
          nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias))
        (fun _ => (modVal .ferm w : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
    intro qrows qBias hqr
    refine soundJudge.weaken (scalePlain_sound env hw (negModConst .ferm w qConst) k _ _) fun _ hdvd => ?_
    have h0 := Int.modEq_zero_iff_dvd.mpr hdvd
    exact Int.modEq_zero_iff_dvd.mp ((ferm_quad_lin_neg2c_congr env hw hqr hk hx1 hx2).symm.trans h0)
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact soundJudge.bind (soundJudge.pure _ (by simp [listWordSum])) fun _ hqr => htail _ 0 hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact soundJudge.bind (signedSqrFermRows_sound env hw a) fun _ ⟨_, hqr⟩ =>
      htail _ (signedSqrFermBias w) (hqr.trans ((ha.mul ha).add_right _))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact soundJudge.bind (signedMulFermRows_sound env hw a b) fun _ ⟨_, hqr⟩ =>
      htail _ (signedMulFermBias w) (hqr.trans ((ha.mul hb).add_right _))

theorem separateFermQuadLinNeg2CZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env.toEnvironment x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)])
    (hx2 : (wordVal env.toEnvironment x2 : ℤ) ≡ vx2 [ZMOD (modVal .ferm w : ℤ)])
    (hzero : vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  have htail : ∀ (qrows : List (Word w)) (qBias : ℤ),
      listWordSum env.toEnvironment qrows ≡ vq + qBias [ZMOD (modVal .ferm w : ℤ)] →
      completeJudge env (assertScaledF hw (negModConst .ferm w qConst) k (qrows ++ nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) []
        (qBias + nafFermBias w (negModConst .ferm w qConst) +
          nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias))
        (fun _ => True) := by
    intro qrows qBias hqr
    apply scalePlain_complete env hw (negModConst .ferm w qConst) k _ _
    have hcon := ferm_quad_lin_neg2c_congr env.toEnvironment hw (qConst := qConst) (c1 := c1) (c2 := c2) (cBias := cBias) hqr hk hx1 hx2
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon
  rcases q with _ | ⟨a, _ | b⟩
  · subst hq; exact completeJudge.bind (completeJudge.pure _ (by simp [listWordSum])) fun _ hqr => htail _ 0 hqr
  · rcases hq with ⟨va, ha, rfl⟩
    exact completeJudge.bind (signedSqrFermRows_complete env hw a) fun _ ⟨_, hqr⟩ =>
      htail _ (signedSqrFermBias w) (hqr.trans ((ha.mul ha).add_right _))
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    exact completeJudge.bind (signedMulFermRows_complete env hw a b) fun _ ⟨_, hqr⟩ =>
      htail _ (signedMulFermBias w) (hqr.trans ((ha.mul hb).add_right _))

def assertFermQuadLinNeg2CZero {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit :=
  match q with
  | some (a, some b) => jointCheck hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)
  | _ => separateFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias

def assertFermQuadLinNeg2CZeroCost (w : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  match qk with
  | .mul => jointCheckCost w (negModConst .ferm w qConst) (nafFermRowCount w (negModConst .ferm w c1) + nafFermRowCount w (negModConst .ferm w c2)) 0 (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)
  | _ => separateFermQuadLinNeg2CZeroCost w qk qConst c1 c2 cBias

def assertFermQuadLinNeg2CZeroElab (w : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  match qk with
  | .mul => jointCheckElab w (negModConst .ferm w qConst) (nafFermRowCount w (negModConst .ferm w c1) + nafFermRowCount w (negModConst .ferm w c2)) 0
  | _ => separateFermQuadLinNeg2CZeroElab w qk qConst c1 c2 cBias

theorem assertFermQuadLinNeg2CZero_cost {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (assertFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (assertFermQuadLinNeg2CZeroCost w (mersQuadKind q) qConst c1 c2 cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinNeg2CZero_cost hw none k x1 x2 qConst c1 c2 cBias
  · exact separateFermQuadLinNeg2CZero_cost hw (some (a, none)) k x1 x2 qConst c1 c2 cBias
  · refine costIs_eq (jointCheck_cost hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)) ?_
    simp only [assertFermQuadLinNeg2CZeroCost, mersQuadKind, List.length_append, nafFermRows_len, List.length_nil]

theorem assertFermQuadLinNeg2CZero_elab {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (assertFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (assertFermQuadLinNeg2CZeroElab w (mersQuadKind q) qConst c1 c2 cBias) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinNeg2CZero_elab hw none k x1 x2 qConst c1 c2 cBias
  · exact separateFermQuadLinNeg2CZero_elab hw (some (a, none)) k x1 x2 qConst c1 c2 cBias
  · refine ElabSpec.eq (jointCheck_elab hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)) ?_
    simp only [assertFermQuadLinNeg2CZeroElab, mersQuadKind, List.length_append, nafFermRows_len, List.length_nil]

theorem assertFermQuadLinNeg2CZero_checked {aff : Prop} {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : aff → match q with | none => True | some (a, some b) => GF2Core.AffineW a ∧ GF2Core.AffineW b | some (a, none) => GF2Core.AffineW a)
    (hk : aff → GF2Core.AffineW k) (hx1 : aff → GF2Core.AffineW x1) (hx2 : aff → GF2Core.AffineW x2) :
    Checked aff (assertFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinNeg2CZero_checked hw none k x1 x2 qConst c1 c2 cBias hq hk hx1 hx2
  · exact separateFermQuadLinNeg2CZero_checked hw (some (a, none)) k x1 x2 qConst c1 c2 cBias hq hk hx1 hx2
  · refine jointCheck_checked hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)
      (fun h => (hq h).1) (fun h => (hq h).2) hk (fun h x hx => ?_) (by simp)
    rcases List.mem_append.mp hx with hx | hx
    · exact affine_nafFermRows _ (hx1 h ) x hx
    · exact affine_nafFermRows _ (hx2 h ) x hx

theorem assertFermQuadLinNeg2CZero_safe {n w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : match q with | none => True | some (a, some b) => ReadsW n a ∧ ReadsW n b | some (a, none) => ReadsW n a)
    (hk : ReadsW n k) (hx1 : ReadsW n x1) (hx2 : ReadsW n x2) :
    Safe n (assertFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinNeg2CZero_safe hw none k x1 x2 qConst c1 c2 cBias hq hk hx1 hx2
  · exact separateFermQuadLinNeg2CZero_safe hw (some (a, none)) k x1 x2 qConst c1 c2 cBias hq hk hx1 hx2
  · refine jointCheck_safe hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias)
      hq.1 hq.2 hk (fun x hx => ?_) (by simp)
    rcases List.mem_append.mp hx with hx | hx
    · exact reads_nafFermRows _ (hx1) x hx
    · exact reads_nafFermRows _ (hx2) x hx

theorem assertFermQuadLinNeg2CZero_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)])
    (hx2 : (wordVal env x2 : ℤ) ≡ vx2 [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (assertFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinNeg2CZero_sound env hw none k x1 x2 qConst c1 c2 cBias vq vk vx1 vx2 hq hk hx1 hx2
  · exact separateFermQuadLinNeg2CZero_sound env hw (some (a, none)) k x1 x2 qConst c1 c2 cBias vq vk vx1 vx2 hq hk hx1 hx2
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    have hc := ferm_quad_lin_neg2c_congr env hw (qrows := []) (vq := va * vb)
      (qConst := qConst) (c1 := c1) (c2 := c2) (qBias := -(va * vb)) (cBias := cBias) (by simp [listWordSum]) hk hx1 hx2
    have hm : va * vb + listWordSum env (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) + listWordSum env (nafFermRows (negModConst .ferm w qConst) k)
        + (wireListVal env [] : ℤ) - (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias) ≡
        va * vb - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .ferm w : ℤ)] := by
      convert hc using 1 <;> simp only [listWordSum_append, listWordSum, wireListVal, List.map_nil, List.sum_nil, Nat.cast_zero] <;> ring
    refine soundJudge.weaken (jointCheck_sound env hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias) va vb ha hb) (fun _ hd => ?_)
    exact Int.modEq_zero_iff_dvd.mp (hm.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))

theorem assertFermQuadLinNeg2CZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (q : Option (Word (w + 1) × Option (Word (w + 1))))
    (k x1 x2 : Word (w + 1)) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : match q with
      | none => vq = 0
      | some (a, some b) => ∃ va vb, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧
          (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * vb
      | some (a, none) => ∃ va, (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)] ∧ vq = va * va)
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hx1 : (wordVal env.toEnvironment x1 : ℤ) ≡ vx1 [ZMOD (modVal .ferm w : ℤ)])
    (hx2 : (wordVal env.toEnvironment x2 : ℤ) ≡ vx2 [ZMOD (modVal .ferm w : ℤ)])
    (hzero : vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (assertFermQuadLinNeg2CZero hw q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  rcases q with _ | ⟨a, _ | b⟩
  · exact separateFermQuadLinNeg2CZero_complete env hw none k x1 x2 qConst c1 c2 cBias vq vk vx1 vx2 hq hk hx1 hx2 hzero
  · exact separateFermQuadLinNeg2CZero_complete env hw (some (a, none)) k x1 x2 qConst c1 c2 cBias vq vk vx1 vx2 hq hk hx1 hx2 hzero
  · rcases hq with ⟨va, vb, ha, hb, rfl⟩
    have hc := ferm_quad_lin_neg2c_congr env.toEnvironment hw (qrows := []) (vq := va * vb)
      (qConst := qConst) (c1 := c1) (c2 := c2) (qBias := -(va * vb)) (cBias := cBias) (by simp [listWordSum]) hk hx1 hx2
    have hm : va * vb + listWordSum env.toEnvironment (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) + listWordSum env.toEnvironment (nafFermRows (negModConst .ferm w qConst) k)
        + (wireListVal env.toEnvironment [] : ℤ) - (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias) ≡
        va * vb - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .ferm w : ℤ)] := by
      convert hc using 1 <;> simp only [listWordSum_append, listWordSum, wireListVal, List.map_nil, List.sum_nil, Nat.cast_zero] <;> ring
    refine jointCheck_complete env hw (negModConst .ferm w qConst) a b k (nafFermRows (negModConst .ferm w c1) x1 ++ nafFermRows (negModConst .ferm w c2) x2) [] (nafFermBias w (negModConst .ferm w qConst) + nafFermBias w (negModConst .ferm w c1) + nafFermBias w (negModConst .ferm w c2) - cBias) va vb ha hb ?_
    rw [hzero] at hm
    exact Int.modEq_zero_iff_dvd.mp hm

def assertPairQuadLinNeg2CZero : {ws : List ℕ} → AllPos ws → PairQuad ws →
    PairVec ws → PairVec ws → PairVec ws → ℕ → ℕ → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertMersQuadLinNeg2CZero hw q.headM (pairHeadM k) (pairHeadM x1) (pairHeadM x2) qConst c1 c2 cBias
    assertFermQuadLinNeg2CZero hw q.headF (pairHeadF k) (pairHeadF x1) (pairHeadF x2) qConst c1 c2 cBias
    assertPairQuadLinNeg2CZero (fun u hu => hws u (List.mem_cons_of_mem w hu))
      q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias

def assertPairQuadLinNeg2CZeroCost : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → Count
  | [], _, _, _, _, _ => Count.zero
  | w :: ws, qk, qConst, c1, c2, cBias =>
    assertMersQuadLinNeg2CZeroCost w qk qConst c1 c2 cBias +
    assertFermQuadLinNeg2CZeroCost w qk qConst c1 c2 cBias +
    assertPairQuadLinNeg2CZeroCost ws qk qConst c1 c2 cBias

def assertPairQuadLinNeg2CZeroElab : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → ℕ
  | [], _, _, _, _, _ => 0
  | w :: ws, qk, qConst, c1, c2, cBias =>
    assertMersQuadLinNeg2CZeroElab w qk qConst c1 c2 cBias +
    assertFermQuadLinNeg2CZeroElab w qk qConst c1 c2 cBias +
    assertPairQuadLinNeg2CZeroElab ws qk qConst c1 c2 cBias

theorem assertPairQuadLinNeg2CZero_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
    (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
    CostIs (assertPairQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias)
      (assertPairQuadLinNeg2CZeroCost ws q.kind qConst c1 c2 cBias)
  | [], _, _, _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias =>
    costIs_eq
      (CostIs.bind (assertMersQuadLinNeg2CZero_cost (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst c1 c2 cBias) fun _ =>
       CostIs.bind (assertFermQuadLinNeg2CZero_cost (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst c1 c2 cBias) fun _ =>
       assertPairQuadLinNeg2CZero_cost _ q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias)
      (by simp [assertPairQuadLinNeg2CZeroCost, mersQuadKind_headM, mersQuadKind_headF, pairQuad_tail_kind, count_add_assoc, add_assoc])

theorem assertPairQuadLinNeg2CZero_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
    (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
    ElabSpec (assertPairQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias)
      (assertPairQuadLinNeg2CZeroElab ws q.kind qConst c1 c2 cBias)
  | [], _, _, _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertMersQuadLinNeg2CZero_elab (hws w (List.mem_cons_self ..)) q.headM _ _ _ qConst c1 c2 cBias) fun _ =>
       ElabSpec.bind (assertFermQuadLinNeg2CZero_elab (hws w (List.mem_cons_self ..)) q.headF _ _ _ qConst c1 c2 cBias) fun _ =>
       assertPairQuadLinNeg2CZero_elab _ q.tail (pairTail k) (pairTail x1) (pairTail x2) qConst c1 c2 cBias)
      (by simp [assertPairQuadLinNeg2CZeroElab, mersQuadKind_headM, mersQuadKind_headF, pairQuad_tail_kind, count_add_assoc, add_assoc])

theorem assertPairQuadLinNeg2CZero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      (aff → PairQuadAffine q) → (aff → PairAffine k) → (aff → PairAffine x1) → (aff → PairAffine x2) →
      Checked aff (assertPairQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, c1, c2, cBias, hq, hk, hx1, hx2 => by
    refine Checked.bind (assertMersQuadLinNeg2CZero_checked (hws w (List.mem_cons_self ..)) q.headM km x1m x2m qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.1, (hq h).2.1⟩ | sqr a => cases a; exact (hq h).1)
      (fun h => (hk h).1) (fun h => (hx1 h).1) (fun h => (hx2 h).1)) fun _ _ => ?_
    refine Checked.bind (assertFermQuadLinNeg2CZero_checked (hws w (List.mem_cons_self ..)) q.headF kf x1f x2f qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => cases a; exact (hq h).2.1)
      (fun h => (hk h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertPairQuadLinNeg2CZero_checked _ q.tail kr x1r x2r qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => cases a; exact (hq h).2.2)
      (fun h => (hk h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx2 h).2.2)

theorem assertPairQuadLinNeg2CZero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      PairQuadReads n q → PairReads n k → PairReads n x1 → PairReads n x2 →
      Safe n (assertPairQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, c1, c2, cBias, hq, hk, hx1, hx2 => by
    refine Safe.bind (assertMersQuadLinNeg2CZero_safe (hws w (List.mem_cons_self ..)) q.headM km x1m x2m qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨hq.1.1, hq.2.1⟩ | sqr a => cases a; exact hq.1)
      hk.1 hx1.1 hx2.1) fun _ hm1 _ _ => ?_
    refine Safe.bind (assertFermQuadLinNeg2CZero_safe (hws w (List.mem_cons_self ..)) q.headF kf x1f x2f qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨fun i hi => (hq.1.2.1 i hi).mono hm1, fun i hi => (hq.2.2.1 i hi).mono hm1⟩ | sqr a => cases a; exact fun i hi => (hq.2.1 i hi).mono hm1)
      (fun i hi => (hk.2.1 i hi).mono hm1) (fun i hi => (hx1.2.1 i hi).mono hm1) (fun i hi => (hx2.2.1 i hi).mono hm1)) fun _ hm2 _ _ => ?_
    have hm12 := le_trans hm1 hm2
    exact assertPairQuadLinNeg2CZero_safe _ q.tail kr x1r x2r qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨pairReads_mono hm12 hq.1.2.2, pairReads_mono hm12 hq.2.2.2⟩ | sqr a => cases a; exact pairReads_mono hm12 hq.2.2)
      (pairReads_mono hm12 hk.2.2) (pairReads_mono hm12 hx1.2.2) (pairReads_mono hm12 hx2.2.2)

theorem assertPairQuadLinNeg2CZero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ),
      PairQuadRepresents env q vq →
      PairRepresents env k vk → PairRepresents env x1 vx1 → PairRepresents env x2 vx2 →
      soundJudge env (assertPairQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias)
        (fun _ => ∀ m ∈ pairModList ws, (m : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, c1, c2, cBias, vq, vk, vx1, vx2, hq, hk, hx1, hx2 => by
    refine soundJudge.bind (assertMersQuadLinNeg2CZero_sound env (hws w (List.mem_cons_self ..)) q.headM km x1m x2m qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hk.1 hx1.1 hx2.1) fun _ hm => ?_
    refine soundJudge.bind (assertFermQuadLinNeg2CZero_sound env (hws w (List.mem_cons_self ..)) q.headF kf x1f x2f qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
      hk.2.1 hx1.2.1 hx2.2.1) fun _ hf => ?_
    refine soundJudge.weaken (assertPairQuadLinNeg2CZero_sound env _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
      hk.2.2 hx1.2.2 hx2.2.2) fun _ hrest m hmem => ?_
    simp only [pairModList, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · simpa [modVal] using hm
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertPairQuadLinNeg2CZero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : PairQuad ws)
      (k x1 x2 : PairVec ws) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ),
      PairQuadRepresents env.toEnvironment q vq →
      PairRepresents env.toEnvironment k vk → PairRepresents env.toEnvironment x1 vx1 → PairRepresents env.toEnvironment x2 vx2 →
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0 →
      completeJudge env (assertPairQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, q, .cons km kf kr, .cons x1m x1f x1r, .cons x2m x2f x2r, qConst, c1, c2, cBias, vq, vk, vx1, vx2, hq, hk, hx1, hx2, hzero => by
    refine completeJudge.bind (assertMersQuadLinNeg2CZero_complete env (hws w (List.mem_cons_self ..)) q.headM km x1m x2m qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hk.1 hx1.1 hx2.1 hzero) fun _ _ => ?_
    refine completeJudge.bind (assertFermQuadLinNeg2CZero_complete env (hws w (List.mem_cons_self ..)) q.headF kf x1f x2f qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
      hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
    exact assertPairQuadLinNeg2CZero_complete env _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
      hk.2.2 hx1.2.2 hx2.2.2 hzero

def assertFermVecQuadLinNeg2CZero : {ws : List ℕ} → AllPos ws → FermQuad ws →
    FermVec ws → FermVec ws → FermVec ws → ℕ → ℕ → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    assertFermQuadLinNeg2CZero hw q.head (fermHead k) (fermHead x1) (fermHead x2) qConst c1 c2 cBias
    assertFermVecQuadLinNeg2CZero (fun u hu => hws u (List.mem_cons_of_mem w hu))
      q.tail (fermTail k) (fermTail x1) (fermTail x2) qConst c1 c2 cBias

def assertFermVecQuadLinNeg2CZeroCost : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → Count
  | [], _, _, _, _, _ => Count.zero
  | w :: ws, qk, qConst, c1, c2, cBias =>
    assertFermQuadLinNeg2CZeroCost w qk qConst c1 c2 cBias +
    assertFermVecQuadLinNeg2CZeroCost ws qk qConst c1 c2 cBias

def assertFermVecQuadLinNeg2CZeroElab : List ℕ → RnsQuadKind → ℕ → ℕ → ℕ → ℤ → ℕ
  | [], _, _, _, _, _ => 0
  | w :: ws, qk, qConst, c1, c2, cBias =>
    assertFermQuadLinNeg2CZeroElab w qk qConst c1 c2 cBias +
    assertFermVecQuadLinNeg2CZeroElab ws qk qConst c1 c2 cBias

theorem assertFermVecQuadLinNeg2CZero_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
    (k x1 x2 : FermVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
    CostIs (assertFermVecQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias)
      (assertFermVecQuadLinNeg2CZeroCost ws q.kind qConst c1 c2 cBias)
  | [], _, _, _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias =>
    costIs_eq
      (CostIs.bind (assertFermQuadLinNeg2CZero_cost (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst c1 c2 cBias) fun _ =>
       assertFermVecQuadLinNeg2CZero_cost _ q.tail (fermTail k) (fermTail x1) (fermTail x2) qConst c1 c2 cBias)
      (by simp [assertFermVecQuadLinNeg2CZeroCost, mersQuadKind_fermHead, fermQuad_tail_kind])

theorem assertFermVecQuadLinNeg2CZero_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
    (k x1 x2 : FermVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
    ElabSpec (assertFermVecQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias)
      (assertFermVecQuadLinNeg2CZeroElab ws q.kind qConst c1 c2 cBias)
  | [], _, _, _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, hws, q, k, x1, x2, qConst, c1, c2, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertFermQuadLinNeg2CZero_elab (hws w (List.mem_cons_self ..)) q.head _ _ _ qConst c1 c2 cBias) fun _ =>
       assertFermVecQuadLinNeg2CZero_elab _ q.tail (fermTail k) (fermTail x1) (fermTail x2) qConst c1 c2 cBias)
      (by simp [assertFermVecQuadLinNeg2CZeroElab, mersQuadKind_fermHead, fermQuad_tail_kind])

theorem assertFermVecQuadLinNeg2CZero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (k x1 x2 : FermVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      (aff → FermQuadAffine q) → (aff → FermAffine k) → (aff → FermAffine x1) → (aff → FermAffine x2) →
      Checked aff (assertFermVecQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, q, .cons kf kr, .cons x1f x1r, .cons x2f x2r, qConst, c1, c2, cBias, hq, hk, hx1, hx2 => by
    refine Checked.bind (assertFermQuadLinNeg2CZero_checked (hws w (List.mem_cons_self ..)) q.head kf x1f x2f qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.1, (hq h).2.1⟩ | sqr a => cases a; exact (hq h).1)
      (fun h => (hk h).1) (fun h => (hx1 h).1) (fun h => (hx2 h).1)) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_checked _ q.tail kr x1r x2r qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨(hq h).1.2, (hq h).2.2⟩ | sqr a => cases a; exact (hq h).2)
      (fun h => (hk h).2) (fun h => (hx1 h).2) (fun h => (hx2 h).2)

theorem assertFermVecQuadLinNeg2CZero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (k x1 x2 : FermVec ws) (qConst c1 c2 : ℕ) (cBias : ℤ),
      FermQuadReads n q → FermReads n k → FermReads n x1 → FermReads n x2 →
      Safe n (assertFermVecQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, q, .cons kf kr, .cons x1f x1r, .cons x2f x2r, qConst, c1, c2, cBias, hq, hk, hx1, hx2 => by
    refine Safe.bind (assertFermQuadLinNeg2CZero_safe (hws w (List.mem_cons_self ..)) q.head kf x1f x2f qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨hq.1.1, hq.2.1⟩ | sqr a => cases a; exact hq.1)
      hk.1 hx1.1 hx2.1) fun _ hm1 _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_safe _ q.tail kr x1r x2r qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => cases a; cases b; exact ⟨fermReads_mono hm1 hq.1.2, fermReads_mono hm1 hq.2.2⟩ | sqr a => cases a; exact fermReads_mono hm1 hq.2)
      (fermReads_mono hm1 hk.2) (fermReads_mono hm1 hx1.2) (fermReads_mono hm1 hx2.2)

theorem assertFermVecQuadLinNeg2CZero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (k x1 x2 : FermVec ws) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ),
      FermQuadRepresents env q vq →
      FermRepresents env k vk → FermRepresents env x1 vx1 → FermRepresents env x2 vx2 →
      soundJudge env (assertFermVecQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias)
        (fun _ => ∀ m ∈ fermModList ws, (m : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, q, .cons kf kr, .cons x1f x1r, .cons x2f x2r, qConst, c1, c2, cBias, vq, vk, vx1, vx2, hq, hk, hx1, hx2 => by
    refine soundJudge.bind (assertFermQuadLinNeg2CZero_sound env (hws w (List.mem_cons_self ..)) q.head kf x1f x2f qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hk.1 hx1.1 hx2.1) fun _ hf => ?_
    refine soundJudge.weaken (assertFermVecQuadLinNeg2CZero_sound env _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2, hb.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2, rfl⟩)
      hk.2 hx1.2 hx2.2) fun _ hrest m hmem => ?_
    simp only [fermModList, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertFermVecQuadLinNeg2CZero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) (q : FermQuad ws)
      (k x1 x2 : FermVec ws) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ),
      FermQuadRepresents env.toEnvironment q vq →
      FermRepresents env.toEnvironment k vk → FermRepresents env.toEnvironment x1 vx1 → FermRepresents env.toEnvironment x2 vx2 →
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0 →
      completeJudge env (assertFermVecQuadLinNeg2CZero hws q k x1 x2 qConst c1 c2 cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, q, .cons kf kr, .cons x1f x1r, .cons x2f x2r, qConst, c1, c2, cBias, vq, vk, vx1, vx2, hq, hk, hx1, hx2, hzero => by
    refine completeJudge.bind (assertFermQuadLinNeg2CZero_complete env (hws w (List.mem_cons_self ..)) q.head kf x1f x2f qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.1, hb.1, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.1, rfl⟩)
      hk.1 hx1.1 hx2.1 hzero) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_complete env _ q.tail kr x1r x2r qConst c1 c2 cBias vq vk vx1 vx2
      (by cases q with
        | empty => exact hq
        | mul a b => cases a; cases b; rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2, hb.2, rfl⟩
        | sqr a => cases a; rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2, rfl⟩)
      hk.2 hx1.2 hx2.2 hzero

def rnsAssertQuadLinNeg2CZero (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2Rows q
  let qNeg := negModConst .pow2 pow2W qConst
  let c1Neg := negModConst .pow2 pow2W c1
  let c2Neg := negModConst .pow2 pow2W c2
  let p2rows := qrows ++ nafPow2Rows qNeg k.p2 ++ nafPow2Rows c1Neg x1.p2 ++ nafPow2Rows c2Neg x2.p2
  let p2bias := nafPow2Bias pow2W qNeg + nafPow2Bias pow2W c1Neg + nafPow2Bias pow2W c2Neg - cBias
  assertZeroModRows .pow2 pow2W_pos p2rows p2bias
  assertPairQuadLinNeg2CZero pairWs_pos q.toPair k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
  assertFermVecQuadLinNeg2CZero fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroCost (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pow2W qConst
  let c1Neg := negModConst .pow2 pow2W c1
  let c2Neg := negModConst .pow2 pow2W c2
  let nP2 := quadPow2RowCount qk + nafPow2RowCount pow2W qNeg +
    nafPow2RowCount pow2W c1Neg + nafPow2RowCount pow2W c2Neg
  let p2bias := nafPow2Bias pow2W qNeg + nafPow2Bias pow2W c1Neg + nafPow2Bias pow2W c2Neg - cBias
  ⟨quadPow2Ands qk, quadPow2Ands qk⟩ +
  assertZeroModRowsCost .pow2 pow2W nP2 p2bias +
  assertPairQuadLinNeg2CZeroCost pairWs qk qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroCost fermWs qk qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroElab (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pow2W qConst
  let c1Neg := negModConst .pow2 pow2W c1
  let c2Neg := negModConst .pow2 pow2W c2
  let nP2 := quadPow2RowCount qk + nafPow2RowCount pow2W qNeg +
    nafPow2RowCount pow2W c1Neg + nafPow2RowCount pow2W c2Neg
  let p2bias := nafPow2Bias pow2W qNeg + nafPow2Bias pow2W c1Neg + nafPow2Bias pow2W c2Neg - cBias
  quadPow2Ands qk +
  assertZeroModRowsElab .pow2 pow2W nP2 p2bias +
  assertPairQuadLinNeg2CZeroElab pairWs qk qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroElab fermWs qk qConst c1 c2 cBias

theorem rnsAssertQuadLinNeg2CZero_cost (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZero q k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroCost q.kind qConst c1 c2 cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2Rows_cost q) (quadPow2Rows_output_len q) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pow2W
       (quadPow2RowCount q.kind + nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst) +
         nafPow2RowCount pow2W (negModConst .pow2 pow2W c1) + nafPow2RowCount pow2W (negModConst .pow2 pow2W c2))
       (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) + nafPow2Bias pow2W (negModConst .pow2 pow2W c1) +
         nafPow2Bias pow2W (negModConst .pow2 pow2W c2) - cBias))
       (assertZeroModRows_cost .pow2 pow2W_pos _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     CostIs.bind (assertPairQuadLinNeg2CZero_cost pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_cost fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroCost, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, count_add_assoc, add_assoc])

theorem rnsAssertQuadLinNeg2CZero_elab (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZero q k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroElab q.kind qConst c1 c2 cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2Rows_elab q) (quadPow2Rows_output_len q) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pow2W
       (quadPow2RowCount q.kind + nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst) +
         nafPow2RowCount pow2W (negModConst .pow2 pow2W c1) + nafPow2RowCount pow2W (negModConst .pow2 pow2W c2))
       (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) + nafPow2Bias pow2W (negModConst .pow2 pow2W c1) +
         nafPow2Bias pow2W (negModConst .pow2 pow2W c2) - cBias))
       (assertZeroModRows_elab .pow2 pow2W_pos _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     ElabSpec.bind (assertPairQuadLinNeg2CZero_elab pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_elab fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroElab, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, add_assoc])

theorem rnsAssertQuadLinNeg2CZero_checked {aff : Prop} (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : aff → RnsQuadAffine q) (hk : aff → RnsAffine k) (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZero q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2Rows_checked hq) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 pow2W_pos _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact hqr h x hx
    · exact affine_nafPow2Rows _ (hk h).1 x hx
    · exact affine_nafPow2Rows _ (hx1 h).1 x hx
    · exact affine_nafPow2Rows _ (hx2 h).1 x hx
  · refine Checked.bind (assertPairQuadLinNeg2CZero_checked pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => exact (hq h).2.1)
      (fun h => (hk h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_checked fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => exact (hq h).2.2)
      (fun h => (hk h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx2 h).2.2)

theorem rnsAssertQuadLinNeg2CZero_safe {n : ℕ} (q : RnsQuad) (k x1 x2 : RnsVal)
    (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : RnsQuadReads n q) (hk : RnsReads n k) (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZero q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2Rows_safe hq) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 pow2W_pos _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact hqr x hx
    · exact reads_nafPow2Rows _ (fun i hi => (hk.1 i hi).mono hm1) x hx
    · exact reads_nafPow2Rows _ (fun i hi => (hx1.1 i hi).mono hm1) x hx
    · exact reads_nafPow2Rows _ (fun i hi => (hx2.1 i hi).mono hm1) x hx
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinNeg2CZero_safe pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨pairReads_mono hm12 hq.1.2.1, pairReads_mono hm12 hq.2.2.1⟩ | sqr a => exact pairReads_mono hm12 hq.2.1)
      (pairReads_mono hm12 hk.2.1) (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinNeg2CZero_safe fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨fermReads_mono hm123 hq.1.2.2, fermReads_mono hm123 hq.2.2.2⟩ | sqr a => exact fermReads_mono hm123 hq.2.2)
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2) (fermReads_mono hm123 hx2.2.2)

private theorem pow2_quad_lin_neg2c_congr (env : Environment K)
    {qrows : List (Word pow2W)} {k x1 x2 : RnsVal}
    {qConst c1 c2 : ℕ} {cBias vq vk vx1 vx2 : ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hk : RnsRepresents env k vk) (hx1 : RnsRepresents env x1 vx1) (hx2 : RnsRepresents env x2 vx2) :
    listWordSum env (qrows ++ nafPow2Rows (negModConst .pow2 pow2W qConst) k.p2 ++
        nafPow2Rows (negModConst .pow2 pow2W c1) x1.p2 ++ nafPow2Rows (negModConst .pow2 pow2W c2) x2.p2) -
      (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) + nafPow2Bias pow2W (negModConst .pow2 pow2W c1) +
        nafPow2Bias pow2W (negModConst .pow2 pow2W c2) - cBias) ≡
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  simp only [listWordSum_append]
  have hcm0 := (listWordSum_nafPow2Rows env (negModConst .pow2 pow2W qConst) k.p2).trans
    ((negModConst_mod .pow2 pow2W_pos qConst).mul hk.1)
  have hcm1 := (listWordSum_nafPow2Rows env (negModConst .pow2 pow2W c1) x1.p2).trans
    ((negModConst_mod .pow2 pow2W_pos c1).mul hx1.1)
  have hcm2 := (listWordSum_nafPow2Rows env (negModConst .pow2 pow2W c2) x2.p2).trans
    ((negModConst_mod .pow2 pow2W_pos c2).mul hx2.1)
  have h1 := (((hq.add hcm0).add hcm1).add hcm2).sub_right (-cBias)
  convert h1 using 1 <;> ring

theorem rnsAssertQuadLinNeg2CZero_sound (env : Environment K) (q : RnsQuad)
    (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : RnsQuadRepresents env q vq)
    (hk : RnsRepresents env k vk) (hx1 : RnsRepresents env x1 vx1) (hx2 : RnsRepresents env x2 vx2)
    (habs : 2 * |vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias| < (rnsLimit : ℤ)) :
    soundJudge env (rnsAssertQuadLinNeg2CZero q k x1 x2 qConst c1 c2 cBias)
      (fun _ => vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) := by
  refine soundJudge.bind (quadPow2Rows_sound env hq) fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env pow2W_pos _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinNeg2CZero_sound env pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinNeg2CZero_sound env fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    hk.2.2 hx1.2.2 hx2.2.2) fun _ hferm => ?_
  apply rnsCRT_unique _ habs
  intro m hmem
  simp only [rnsModList, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_quad_lin_neg2c_congr env hqr hk hx1 hx2).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZero_complete (env : ProverEnvironment K) (q : RnsQuad)
    (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : RnsQuadRepresents env.toEnvironment q vq)
    (hk : RnsRepresents env.toEnvironment k vk)
    (hx1 : RnsRepresents env.toEnvironment x1 vx1)
    (hx2 : RnsRepresents env.toEnvironment x2 vx2)
    (hzero : vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZero q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  refine completeJudge.bind (quadPow2Rows_complete env hq) fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env pow2W_pos _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr env.toEnvironment (qConst := qConst) (c1 := c1) (c2 := c2) (cBias := cBias) hqr hk hx1 hx2
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinNeg2CZero_complete env pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinNeg2CZero_complete env fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    hk.2.2 hx1.2.2 hx2.2.2 hzero

/-! ### `neg3SqrModRows` and `rnsAssertMulSub3SqrLinZero`:
    `a * b - 3 * u^2 - qConst * k + cBias ≡ 0 (mod rnsLcm)` -/

abbrev AllGe2 (ws : List ℕ) : Prop := ∀ w ∈ ws, 2 ≤ w

theorem allGe2_allPos {ws : List ℕ} (h : AllGe2 ws) : AllPos ws :=
  fun w hw => Nat.le_trans (by decide) (h w hw)

theorem pairWs_ge2 : AllGe2 pairWs := by decide
theorem fermWs_ge2 : AllGe2 fermWs := by decide

def neg3SqrModRows (k : ModKind) {w : ℕ} (hw : 2 ≤ w) : List (Word w) → List (Word w)
  | [] => []
  | r :: rs =>
    let r2 := match k with
      | .pow2 => notWord (shlTruncWord 1 r)
      | .mers => notWord (rotlWord 1 (by omega) r)
      | .ferm => notWord (negRotlWord 1 (by omega) r)
    r2 :: notWord r :: neg3SqrModRows k hw rs

def neg3SqrModBias (k : ModKind) (n : ℕ) : ℤ :=
  match k with
  | .pow2 => 2 * (n : ℤ)
  | .mers => 0
  | .ferm => 5 * (n : ℤ)

theorem neg3SqrModRows_len (k : ModKind) {w : ℕ} (hw : 2 ≤ w) (rows : List (Word w)) :
    (neg3SqrModRows k hw rows).length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [neg3SqrModRows, ih]; omega

theorem affine_neg3SqrModRows (k : ModKind) {w : ℕ} (hw : 2 ≤ w) {rows : List (Word w)}
    (hrows : ∀ x ∈ rows, GF2Core.AffineW x) :
    ∀ y ∈ neg3SqrModRows k hw rows, GF2Core.AffineW y := by
  induction rows with
  | nil => intro y hy; cases hy
  | cons r rs ih =>
    intro y hy
    simp only [neg3SqrModRows, List.mem_cons] at hy
    have hr := hrows r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, GF2Core.AffineW x := fun x hx => hrows x (List.mem_cons_of_mem _ hx)
    rcases hy with rfl | rfl | hy
    · cases k with
      | pow2 => exact affine_notWord (affine_shlTruncWord 1 hr)
      | mers => exact affine_notWord (affine_rotlWord 1 _ hr)
      | ferm => exact affine_notWord (affine_negRotlWord 1 _ hr)
    · exact affine_notWord hr
    · exact ih hrs y hy

theorem reads_neg3SqrModRows (k : ModKind) {w n : ℕ} (hw : 2 ≤ w) {rows : List (Word w)}
    (hrows : ∀ x ∈ rows, ReadsW n x) :
    ∀ y ∈ neg3SqrModRows k hw rows, ReadsW n y := by
  induction rows with
  | nil => intro y hy; cases hy
  | cons r rs ih =>
    intro y hy
    simp only [neg3SqrModRows, List.mem_cons] at hy
    have hr := hrows r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, ReadsW n x := fun x hx => hrows x (List.mem_cons_of_mem _ hx)
    rcases hy with rfl | rfl | hy
    · cases k with
      | pow2 => exact reads_notWord (reads_shlTruncWord 1 hr)
      | mers => exact reads_notWord (reads_rotlWord 1 _ hr)
      | ferm => exact reads_notWord (reads_negRotlWord 1 _ hr)
    · exact reads_notWord hr
    · exact ih hrs y hy

private theorem neg3SqrModRows_step (env : Environment K) (k : ModKind) {w : ℕ} (hw : 2 ≤ w) (r : Word w) :
    (wordVal env (match k with
      | .pow2 => notWord (shlTruncWord 1 r)
      | .mers => notWord (rotlWord 1 (by omega) r)
      | .ferm => notWord (negRotlWord 1 (by omega) r)) : ℤ) +
    (wordVal env (notWord r) : ℤ) + neg3SqrModBias k 1 ≡
      -3 * (wordVal env r : ℤ) [ZMOD (modVal k w : ℤ)] := by
  cases k with
  | pow2 =>
    have h1 := wordVal_notWord_pow2 env (shlTruncWord 1 r)
    have hshl := wordVal_shlTruncWord_mod env 1 (by omega) r
    have h2 := wordVal_notWord_pow2 env r
    have h1' : (wordVal env (notWord (shlTruncWord 1 r)) : ℤ) ≡ -(2 * (wordVal env r : ℤ)) - 1 [ZMOD (modVal .pow2 w : ℤ)] := by
      have hm := hshl.neg
      simp only [modVal] at h1 ⊢
      have := h1.trans (hm.sub_right 1)
      convert this using 1; ring
    have hc := (h1'.add h2).add_right 2
    simp only [neg3SqrModBias, Nat.cast_one]
    convert hc using 1 <;> ring
  | mers =>
    have h1 := wordVal_notWord_mers env (rotlWord 1 (by omega) r)
    have hrot := wordVal_rotlWord_mod env 1 (by omega) r
    have h2 := wordVal_notWord_mers env r
    have h1' : (wordVal env (notWord (rotlWord 1 (by omega) r)) : ℤ) ≡ -(2 * (wordVal env r : ℤ)) [ZMOD (modVal .mers w : ℤ)] := by
      have hm := hrot.neg
      have := h1.trans hm
      convert this using 1; ring
    have hc := (h1'.add h2).add_right 0
    simp only [neg3SqrModBias]
    convert hc using 1 <;> ring
  | ferm =>
    have hnot1 : (wordVal env (notWord (negRotlWord 1 (by omega) r)) : ℤ) + 2 ≡
        -(wordVal env (negRotlWord 1 (by omega) r) : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have hn := wordVal_notWord env (negRotlWord 1 (by omega) r)
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨-1, by zify at hn; linarith⟩
    have hrot := wordVal_negRotlWord_mod env 1 (by omega) r
    have hnot2 : (wordVal env (notWord r) : ℤ) + 2 ≡ -(wordVal env r : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
      have hn := wordVal_notWord env r
      rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
      exact ⟨-1, by zify at hn; linarith⟩
    have h1' : (wordVal env (notWord (negRotlWord 1 (by omega) r)) : ℤ) + 3 ≡
        -(2 * (wordVal env r : ℤ)) [ZMOD (modVal .ferm w : ℤ)] := by
      have hm := hrot.neg
      have hcomb := hnot1.trans hm
      rw [Int.modEq_iff_dvd] at hcomb ⊢
      rcases hcomb with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      linarith [show (2 ^ 1 : ℤ) = 2 by norm_num]
    have hc := h1'.add hnot2
    simp only [neg3SqrModBias, Nat.cast_one]
    convert hc using 1 <;> ring

theorem listWordSum_neg3SqrModRows (env : Environment K) (k : ModKind) {w : ℕ} (hw : 2 ≤ w)
    (rows : List (Word w)) :
    listWordSum env (neg3SqrModRows k hw rows) + neg3SqrModBias k rows.length ≡
      -3 * listWordSum env rows [ZMOD (modVal k w : ℤ)] := by
  induction rows with
  | nil => cases k <;> simp [neg3SqrModRows, neg3SqrModBias, listWordSum]
  | cons r rs ih =>
    simp only [neg3SqrModRows, listWordSum, List.length_cons]
    have hstep := neg3SqrModRows_step env k hw r
    have hcomb := hstep.add ih
    have hbias : neg3SqrModBias k (rs.length + 1) = neg3SqrModBias k 1 + neg3SqrModBias k rs.length := by
      cases k <;> simp [neg3SqrModBias] <;> ring
    rw [hbias]
    convert hcomb using 1 <;> ring

def assertMersMulSub3SqrLinZero {w : ℕ} (hw : 2 ≤ w) (a b u k : Word w)
    (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let arows ← mulMersRowsOpt a b
  let srows ← xorSqrMersRows (by omega) u
  let qNeg := negModConst .mers w qConst
  let rows := arows ++ neg3SqrModRows .mers hw srows ++ nafMersRows qNeg k
  assertZeroModRows .mers (by omega) rows (-mulMersBiasOpt w - cBias)

def assertMersMulSub3SqrLinZeroCost (w qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .mers w qConst
  let nRows := mulMersRowCountOpt w + 2 * xorSqrMersRowCount w + nafMersRowCount w qNeg
  ⟨mulMersAndsOpt w + 0, mulMersAndsOpt w + 0⟩ +
  assertZeroModRowsCost .mers w nRows (-mulMersBiasOpt w - cBias)

def assertMersMulSub3SqrLinZeroElab (w qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .mers w qConst
  let nRows := mulMersRowCountOpt w + 2 * xorSqrMersRowCount w + nafMersRowCount w qNeg
  mulMersAndsOpt w + 0 +
  assertZeroModRowsElab .mers w nRows (-mulMersBiasOpt w - cBias)

theorem assertMersMulSub3SqrLinZero_cost {w : ℕ} (hw : 2 ≤ w) (a b u k : Word w)
    (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertMersMulSub3SqrLinZero hw a b u k qConst cBias)
      (assertMersMulSub3SqrLinZeroCost w qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (mulMersRowsOpt_cost a b) (mulMersRowsOpt_output_len a b) fun arows hal =>
     costIs_bind_pred (xorSqrMersRows_cost (by omega) u) (xorSqrMersRows_output_len (by omega) u) fun srows hsl =>
     costIs_eq (c₂ := assertZeroModRowsCost .mers w
       (mulMersRowCountOpt w + 2 * xorSqrMersRowCount w + nafMersRowCount w (negModConst .mers w qConst)) (-mulMersBiasOpt w - cBias))
       (assertZeroModRows_cost .mers (by omega) _ (-mulMersBiasOpt w - cBias))
       (by simp [hal, hsl, neg3SqrModRows_len, nafMersRows_len, add_assoc]))
    (by
      dsimp only [assertMersMulSub3SqrLinZeroCost]
      rw [← count_add_assoc]
      rfl)

theorem assertMersMulSub3SqrLinZero_elab {w : ℕ} (hw : 2 ≤ w) (a b u k : Word w)
    (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertMersMulSub3SqrLinZero hw a b u k qConst cBias)
      (assertMersMulSub3SqrLinZeroElab w qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (mulMersRowsOpt_elab a b) (mulMersRowsOpt_output_len a b) fun arows hal =>
     elabSpec_bind_pred (xorSqrMersRows_elab (by omega) u) (xorSqrMersRows_output_len (by omega) u) fun srows hsl =>
     ElabSpec.eq (l₂ := assertZeroModRowsElab .mers w
       (mulMersRowCountOpt w + 2 * xorSqrMersRowCount w + nafMersRowCount w (negModConst .mers w qConst)) (-mulMersBiasOpt w - cBias))
       (assertZeroModRows_elab .mers (by omega) _ (-mulMersBiasOpt w - cBias))
       (by simp [hal, hsl, neg3SqrModRows_len, nafMersRows_len, add_assoc]))
    (by simp [assertMersMulSub3SqrLinZeroElab, add_assoc])

theorem assertMersMulSub3SqrLinZero_checked {aff : Prop} {w : ℕ} (hw : 2 ≤ w) (a b u k : Word w)
    (qConst : ℕ) (cBias : ℤ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b)
    (hu : aff → GF2Core.AffineW u) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertMersMulSub3SqrLinZero hw a b u k qConst cBias) (fun _ => True) := by
  refine Checked.bind (mulMersRowsOpt_checked a b ha hb) fun arows har => ?_
  refine Checked.bind (xorSqrMersRows_checked (by omega) u hu) fun srows hsr => ?_
  refine assertZeroModRows_checked .mers (by omega) _ (-mulMersBiasOpt w - cBias) fun h x hx => ?_
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx)
  · exact (har h).2 x hx
  · exact affine_neg3SqrModRows .mers hw (fun y hy => (hsr h).2 y hy) x hx
  · exact affine_nafMersRows _ (hk h) x hx

theorem assertMersMulSub3SqrLinZero_safe {n w : ℕ} (hw : 2 ≤ w) (a b u k : Word w)
    (qConst : ℕ) (cBias : ℤ)
    (ha : ReadsW n a) (hb : ReadsW n b) (hu : ReadsW n u) (hk : ReadsW n k) :
    Safe n (assertMersMulSub3SqrLinZero hw a b u k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (mulMersRowsOpt_safe a b ha hb) fun _ hm1 arows har => ?_
  refine Safe.bind (xorSqrMersRows_safe (by omega) u (fun i hi => (hu i hi).mono hm1)) fun _ hm2 srows hsr => ?_
  refine assertZeroModRows_safe .mers (by omega) _ (-mulMersBiasOpt w - cBias) fun x hx => ?_
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx)
  · exact (har.2 x hx).mono hm2
  · exact reads_neg3SqrModRows .mers hw hsr.2 x hx
  · exact reads_nafMersRows _ (fun i hi => (hk i hi).mono (le_trans hm1 hm2)) x hx

private theorem mers_mul_sub_3sqr_congr (env : Environment K) {w : ℕ} (hw : 2 ≤ w)
    {arows srows : List (Word w)} {k : Word w} {qConst : ℕ} {cBias va vb vu vk : ℤ}
    (har : listWordSum env arows + mulMersBiasOpt w ≡ va * vb [ZMOD (modVal .mers w : ℤ)])
    (hsr : listWordSum env srows ≡ vu * vu [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env (arows ++ neg3SqrModRows .mers hw srows ++ nafMersRows (negModConst .mers w qConst) k) - (-mulMersBiasOpt w - cBias) ≡
      va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum_append]
  have hneg := listWordSum_neg3SqrModRows env .mers hw srows
  simp only [neg3SqrModBias, add_zero] at hneg
  have hs3 : listWordSum env (neg3SqrModRows .mers hw srows) ≡ -3 * (vu * vu) [ZMOD (modVal .mers w : ℤ)] :=
    hneg.trans (hsr.mul_left (-3))
  have hcm := (listWordSum_nafMersRows env (by omega) (negModConst .mers w qConst) k).trans
    ((negModConst_mod .mers (by omega) qConst).mul hk)
  have h1 := ((har.add hs3).add hcm).sub_right (-cBias)
  convert h1 using 1 <;> ring

theorem assertMersMulSub3SqrLinZero_sound (env : Environment K) {w : ℕ} (hw : 2 ≤ w)
    (a b u k : Word w) (qConst : ℕ) (cBias va vb vu vk : ℤ)
    (ha : (wordVal env a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)])
    (hb : (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)])
    (hu : (wordVal env u : ℤ) ≡ vu [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)]) :
    soundJudge env (assertMersMulSub3SqrLinZero hw a b u k qConst cBias)
      (fun _ => (modVal .mers w : ℤ) ∣ (va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias)) := by
  refine soundJudge.bind (mulMersRowsOpt_sound env a b) fun _ ⟨_, har⟩ => ?_
  refine soundJudge.bind (xorSqrMersRows_sound env (by omega) u) fun _ ⟨_, hsr⟩ => ?_
  refine soundJudge.weaken (assertZeroModRows_sound .mers env (by omega) _ (-mulMersBiasOpt w - cBias)) fun _ hdvd => ?_
  have h0 := Int.modEq_zero_iff_dvd.mpr hdvd
  exact Int.modEq_zero_iff_dvd.mp
    ((mers_mul_sub_3sqr_congr env hw (har.trans (ha.mul hb)) (hsr.trans (hu.mul hu)) hk).symm.trans h0)

theorem assertMersMulSub3SqrLinZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 2 ≤ w)
    (a b u k : Word w) (qConst : ℕ) (cBias va vb vu vk : ℤ)
    (ha : (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)])
    (hb : (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)])
    (hu : (wordVal env.toEnvironment u : ℤ) ≡ vu [ZMOD (modVal .mers w : ℤ)])
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .mers w : ℤ)])
    (hzero : va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (assertMersMulSub3SqrLinZero hw a b u k qConst cBias) (fun _ => True) := by
  refine completeJudge.bind (mulMersRowsOpt_complete env a b) fun _ ⟨_, har⟩ => ?_
  refine completeJudge.bind (xorSqrMersRows_complete env (by omega) u) fun _ ⟨_, hsr⟩ => ?_
  apply assertZeroModRows_complete .mers env (by omega) _ (-mulMersBiasOpt w - cBias)
  have hcon := mers_mul_sub_3sqr_congr env.toEnvironment hw (qConst := qConst) (cBias := cBias)
    (har.trans (ha.mul hb)) (hsr.trans (hu.mul hu)) hk
  rw [hzero] at hcon
  exact Int.modEq_zero_iff_dvd.mp hcon

def assertFermMulSub3SqrLinZero {w : ℕ} (hw : 2 ≤ w) (a b u k : Word (w + 1))
    (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let arows ← signedMulFermRows a b
  let srows ← signedSqrFermRows (by omega) u
  let qNeg := negModConst .ferm w qConst
  let rows := arows ++ neg3SqrModRows .ferm hw srows ++ nafFermRows qNeg k
  let bias := signedMulFermBias w - 3 * signedSqrFermBias w - neg3SqrModBias .ferm (signedSqrFermRowCount w) +
    nafFermBias w qNeg - cBias
  assertZeroModRows .ferm (by omega) rows bias

def assertFermMulSub3SqrLinZeroCost (w qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .ferm w qConst
  let nRows := signedMulFermRowCount w + 2 * signedSqrFermRowCount w + nafFermRowCount w qNeg
  let bias := signedMulFermBias w - 3 * signedSqrFermBias w - neg3SqrModBias .ferm (signedSqrFermRowCount w) +
    nafFermBias w qNeg - cBias
  ⟨signedMulFermAnds w + (2), signedMulFermAnds w + (2)⟩ +
  assertZeroModRowsCost .ferm w nRows bias

def assertFermMulSub3SqrLinZeroElab (w qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .ferm w qConst
  let nRows := signedMulFermRowCount w + 2 * signedSqrFermRowCount w + nafFermRowCount w qNeg
  let bias := signedMulFermBias w - 3 * signedSqrFermBias w - neg3SqrModBias .ferm (signedSqrFermRowCount w) +
    nafFermBias w qNeg - cBias
  signedMulFermAnds w + (2) +
  assertZeroModRowsElab .ferm w nRows bias

theorem assertFermMulSub3SqrLinZero_cost {w : ℕ} (hw : 2 ≤ w) (a b u k : Word (w + 1))
    (qConst : ℕ) (cBias : ℤ) :
    CostIs (assertFermMulSub3SqrLinZero hw a b u k qConst cBias)
      (assertFermMulSub3SqrLinZeroCost w qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (signedMulFermRows_cost a b) (signedMulFermRows_output_len a b) fun arows hal =>
     costIs_bind_pred (signedSqrFermRows_cost (by omega) u) (signedSqrFermRows_output_len (by omega) u) fun srows hsl =>
     costIs_eq (c₂ := assertZeroModRowsCost .ferm w
       (signedMulFermRowCount w + 2 * signedSqrFermRowCount w + nafFermRowCount w (negModConst .ferm w qConst))
       (signedMulFermBias w - 3 * signedSqrFermBias w - neg3SqrModBias .ferm (signedSqrFermRowCount w) +
         nafFermBias w (negModConst .ferm w qConst) - cBias))
       (assertZeroModRows_cost .ferm (by omega) _ _)
       (by simp [hal, hsl, neg3SqrModRows_len, nafFermRows_len, add_assoc]))
    (by
      dsimp only [assertFermMulSub3SqrLinZeroCost]
      rw [← count_add_assoc]
      rfl)

theorem assertFermMulSub3SqrLinZero_elab {w : ℕ} (hw : 2 ≤ w) (a b u k : Word (w + 1))
    (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (assertFermMulSub3SqrLinZero hw a b u k qConst cBias)
      (assertFermMulSub3SqrLinZeroElab w qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (signedMulFermRows_elab a b) (signedMulFermRows_output_len a b) fun arows hal =>
     elabSpec_bind_pred (signedSqrFermRows_elab (by omega) u) (signedSqrFermRows_output_len (by omega) u) fun srows hsl =>
     ElabSpec.eq (l₂ := assertZeroModRowsElab .ferm w
       (signedMulFermRowCount w + 2 * signedSqrFermRowCount w + nafFermRowCount w (negModConst .ferm w qConst))
       (signedMulFermBias w - 3 * signedSqrFermBias w - neg3SqrModBias .ferm (signedSqrFermRowCount w) +
         nafFermBias w (negModConst .ferm w qConst) - cBias))
       (assertZeroModRows_elab .ferm (by omega) _ _)
       (by simp [hal, hsl, neg3SqrModRows_len, nafFermRows_len, add_assoc]))
    (by simp [assertFermMulSub3SqrLinZeroElab, add_assoc])

theorem assertFermMulSub3SqrLinZero_checked {aff : Prop} {w : ℕ} (hw : 2 ≤ w) (a b u k : Word (w + 1))
    (qConst : ℕ) (cBias : ℤ)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b)
    (hu : aff → GF2Core.AffineW u) (hk : aff → GF2Core.AffineW k) :
    Checked aff (assertFermMulSub3SqrLinZero hw a b u k qConst cBias) (fun _ => True) := by
  refine Checked.bind (signedMulFermRows_checked a b ha hb) fun arows har => ?_
  refine Checked.bind (signedSqrFermRows_checked (by omega) u hu) fun srows hsr => ?_
  refine assertZeroModRows_checked .ferm (by omega) _ _ fun h x hx => ?_
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx)
  · exact (har h).2 x hx
  · exact affine_neg3SqrModRows .ferm hw (fun y hy => (hsr h).2 y hy) x hx
  · exact affine_nafFermRows _ (hk h) x hx

theorem assertFermMulSub3SqrLinZero_safe {n w : ℕ} (hw : 2 ≤ w) (a b u k : Word (w + 1))
    (qConst : ℕ) (cBias : ℤ)
    (ha : ReadsW n a) (hb : ReadsW n b) (hu : ReadsW n u) (hk : ReadsW n k) :
    Safe n (assertFermMulSub3SqrLinZero hw a b u k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (signedMulFermRows_safe a b ha hb) fun _ hm1 arows har => ?_
  refine Safe.bind (signedSqrFermRows_safe (by omega) u (fun i hi => (hu i hi).mono hm1)) fun _ hm2 srows hsr => ?_
  refine assertZeroModRows_safe .ferm (by omega) _ _ fun x hx => ?_
  simp only [List.mem_append] at hx
  rcases hx with ((hx | hx) | hx)
  · exact (har.2 x hx).mono hm2
  · exact reads_neg3SqrModRows .ferm hw hsr.2 x hx
  · exact reads_nafFermRows _ (fun i hi => (hk i hi).mono (le_trans hm1 hm2)) x hx

private theorem ferm_mul_sub_3sqr_congr (env : Environment K) {w : ℕ} (hw : 2 ≤ w)
    {arows srows : List (Word w)} {k : Word (w + 1)} {qConst : ℕ} {cBias va vb vu vk : ℤ}
    (hlen : srows.length = signedSqrFermRowCount w)
    (har : listWordSum env arows ≡ va * vb + signedMulFermBias w [ZMOD (modVal .ferm w : ℤ)])
    (hsr : listWordSum env srows ≡ vu * vu + signedSqrFermBias w [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (arows ++ neg3SqrModRows .ferm hw srows ++ nafFermRows (negModConst .ferm w qConst) k) -
      (signedMulFermBias w - 3 * signedSqrFermBias w - neg3SqrModBias .ferm (signedSqrFermRowCount w) +
        nafFermBias w (negModConst .ferm w qConst) - cBias) ≡
      va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [listWordSum_append]
  have hneg := listWordSum_neg3SqrModRows env .ferm hw srows
  rw [hlen] at hneg
  have hs3 : listWordSum env (neg3SqrModRows .ferm hw srows) + neg3SqrModBias .ferm (signedSqrFermRowCount w) ≡
      -3 * (vu * vu + signedSqrFermBias w) [ZMOD (modVal .ferm w : ℤ)] :=
    hneg.trans (hsr.mul_left (-3))
  have hcm := (listWordSum_nafFermRows env (by omega) (negModConst .ferm w qConst) k).trans
    (((negModConst_mod .ferm (by omega) qConst).mul hk).add_right _)
  have h1 := ((har.add hs3).add hcm).sub_right (signedMulFermBias w - 3 * signedSqrFermBias w + nafFermBias w (negModConst .ferm w qConst) - cBias)
  convert h1 using 1 <;> ring

theorem assertFermMulSub3SqrLinZero_sound (env : Environment K) {w : ℕ} (hw : 2 ≤ w)
    (a b u k : Word (w + 1)) (qConst : ℕ) (cBias va vb vu vk : ℤ)
    (ha : (wordVal env a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hu : (wordVal env u : ℤ) ≡ vu [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)]) :
    soundJudge env (assertFermMulSub3SqrLinZero hw a b u k qConst cBias)
      (fun _ => (modVal .ferm w : ℤ) ∣ (va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias)) := by
  refine soundJudge.bind (signedMulFermRows_sound env (by omega) a b) fun _ ⟨_, har⟩ => ?_
  refine soundJudge.bind (signedSqrFermRows_sound env (by omega) u) fun _ ⟨hsl, hsr⟩ => ?_
  refine soundJudge.weaken (assertZeroModRows_sound .ferm env (by omega) _ _) fun _ hdvd => ?_
  have h0 := Int.modEq_zero_iff_dvd.mpr hdvd
  exact Int.modEq_zero_iff_dvd.mp
    ((ferm_mul_sub_3sqr_congr env hw hsl (har.trans ((ha.mul hb).add_right _))
      (hsr.trans ((hu.mul hu).add_right _)) hk).symm.trans h0)

theorem assertFermMulSub3SqrLinZero_complete (env : ProverEnvironment K) {w : ℕ} (hw : 2 ≤ w)
    (a b u k : Word (w + 1)) (qConst : ℕ) (cBias va vb vu vk : ℤ)
    (ha : (wordVal env.toEnvironment a : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env.toEnvironment b : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)])
    (hu : (wordVal env.toEnvironment u : ℤ) ≡ vu [ZMOD (modVal .ferm w : ℤ)])
    (hk : (wordVal env.toEnvironment k : ℤ) ≡ vk [ZMOD (modVal .ferm w : ℤ)])
    (hzero : va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (assertFermMulSub3SqrLinZero hw a b u k qConst cBias) (fun _ => True) := by
  refine completeJudge.bind (signedMulFermRows_complete env (by omega) a b) fun _ ⟨_, har⟩ => ?_
  refine completeJudge.bind (signedSqrFermRows_complete env (by omega) u) fun _ ⟨hsl, hsr⟩ => ?_
  apply assertZeroModRows_complete .ferm env (by omega) _ _
  have hcon := ferm_mul_sub_3sqr_congr env.toEnvironment hw (qConst := qConst) (cBias := cBias) hsl
    (har.trans ((ha.mul hb).add_right _)) (hsr.trans ((hu.mul hu).add_right _)) hk
  rw [hzero] at hcon
  exact Int.modEq_zero_iff_dvd.mp hcon

def assertPairMulSub3SqrLinZero : {ws : List ℕ} → AllGe2 ws →
    PairVec ws → PairVec ws → PairVec ws → PairVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, a, b, u, k, qConst, cBias => do
    let hw : 2 ≤ w := hws w (List.mem_cons_self ..)
    assertMersMulSub3SqrLinZero hw (pairHeadM a) (pairHeadM b) (pairHeadM u) (pairHeadM k) qConst cBias
    assertFermMulSub3SqrLinZero hw (pairHeadF a) (pairHeadF b) (pairHeadF u) (pairHeadF k) qConst cBias
    assertPairMulSub3SqrLinZero (fun z hz => hws z (List.mem_cons_of_mem w hz))
      (pairTail a) (pairTail b) (pairTail u) (pairTail k) qConst cBias

def assertPairMulSub3SqrLinZeroCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertMersMulSub3SqrLinZeroCost w qConst cBias +
    assertFermMulSub3SqrLinZeroCost w qConst cBias +
    assertPairMulSub3SqrLinZeroCost ws qConst cBias

def assertPairMulSub3SqrLinZeroElab : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qConst, cBias =>
    assertMersMulSub3SqrLinZeroElab w qConst cBias +
    assertFermMulSub3SqrLinZeroElab w qConst cBias +
    assertPairMulSub3SqrLinZeroElab ws qConst cBias

theorem assertPairMulSub3SqrLinZero_cost : ∀ {ws : List ℕ} (hws : AllGe2 ws)
    (a b u k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertPairMulSub3SqrLinZero hws a b u k qConst cBias)
      (assertPairMulSub3SqrLinZeroCost ws qConst cBias)
  | [], _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, a, b, u, k, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertMersMulSub3SqrLinZero_cost (hws w (List.mem_cons_self ..)) _ _ _ _ qConst cBias) fun _ =>
       CostIs.bind (assertFermMulSub3SqrLinZero_cost (hws w (List.mem_cons_self ..)) _ _ _ _ qConst cBias) fun _ =>
       assertPairMulSub3SqrLinZero_cost _ (pairTail a) (pairTail b) (pairTail u) (pairTail k) qConst cBias)
      (by simp [assertPairMulSub3SqrLinZeroCost, count_add_assoc])

theorem assertPairMulSub3SqrLinZero_elab : ∀ {ws : List ℕ} (hws : AllGe2 ws)
    (a b u k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertPairMulSub3SqrLinZero hws a b u k qConst cBias)
      (assertPairMulSub3SqrLinZeroElab ws qConst cBias)
  | [], _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, hws, a, b, u, k, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertMersMulSub3SqrLinZero_elab (hws w (List.mem_cons_self ..)) _ _ _ _ qConst cBias) fun _ =>
       ElabSpec.bind (assertFermMulSub3SqrLinZero_elab (hws w (List.mem_cons_self ..)) _ _ _ _ qConst cBias) fun _ =>
       assertPairMulSub3SqrLinZero_elab _ (pairTail a) (pairTail b) (pairTail u) (pairTail k) qConst cBias)
      (by simp [assertPairMulSub3SqrLinZeroElab, add_assoc])

theorem assertPairMulSub3SqrLinZero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → PairAffine a) → (aff → PairAffine b) → (aff → PairAffine u) → (aff → PairAffine k) →
      Checked aff (assertPairMulSub3SqrLinZero hws a b u k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons um uf ur, .cons km kf kr,
      qConst, cBias, ha, hb, hu, hk =>
    Checked.bind (assertMersMulSub3SqrLinZero_checked (hws w (List.mem_cons_self ..)) am bm um km qConst cBias
      (fun h => (ha h).1) (fun h => (hb h).1) (fun h => (hu h).1) (fun h => (hk h).1)) fun _ _ =>
    Checked.bind (assertFermMulSub3SqrLinZero_checked (hws w (List.mem_cons_self ..)) af bf uf kf qConst cBias
      (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hu h).2.1) (fun h => (hk h).2.1)) fun _ _ =>
    assertPairMulSub3SqrLinZero_checked _ ar br ur kr qConst cBias
      (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hu h).2.2) (fun h => (hk h).2.2)

theorem assertPairMulSub3SqrLinZero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      PairReads n a → PairReads n b → PairReads n u → PairReads n k →
      Safe n (assertPairMulSub3SqrLinZero hws a b u k qConst cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons um uf ur, .cons km kf kr,
      qConst, cBias, ha, hb, hu, hk => by
    refine Safe.bind (assertMersMulSub3SqrLinZero_safe (hws w (List.mem_cons_self ..)) am bm um km qConst cBias
      ha.1 hb.1 hu.1 hk.1) fun _ hm1 _ _ => ?_
    refine Safe.bind (assertFermMulSub3SqrLinZero_safe (hws w (List.mem_cons_self ..)) af bf uf kf qConst cBias
      (fun i hi => (ha.2.1 i hi).mono hm1) (fun i hi => (hb.2.1 i hi).mono hm1)
      (fun i hi => (hu.2.1 i hi).mono hm1) (fun i hi => (hk.2.1 i hi).mono hm1)) fun _ hm2 _ _ => ?_
    have hm12 := le_trans hm1 hm2
    exact assertPairMulSub3SqrLinZero_safe _ ar br ur kr qConst cBias
      (pairReads_mono hm12 ha.2.2) (pairReads_mono hm12 hb.2.2)
      (pairReads_mono hm12 hu.2.2) (pairReads_mono hm12 hk.2.2)

theorem assertPairMulSub3SqrLinZero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : PairVec ws)
      (qConst : ℕ) (cBias va vb vu vk : ℤ),
      PairRepresents env a va → PairRepresents env b vb →
      PairRepresents env u vu → PairRepresents env k vk →
      soundJudge env (assertPairMulSub3SqrLinZero hws a b u k qConst cBias)
        (fun _ => ∀ m ∈ pairModList ws,
          (m : ℤ) ∣ (va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons um uf ur, .cons km kf kr,
      qConst, cBias, va, vb, vu, vk, ha, hb, hu, hk => by
    refine soundJudge.bind (assertMersMulSub3SqrLinZero_sound env (hws w (List.mem_cons_self ..))
      am bm um km qConst cBias va vb vu vk ha.1 hb.1 hu.1 hk.1) fun _ hm => ?_
    refine soundJudge.bind (assertFermMulSub3SqrLinZero_sound env (hws w (List.mem_cons_self ..))
      af bf uf kf qConst cBias va vb vu vk ha.2.1 hb.2.1 hu.2.1 hk.2.1) fun _ hf => ?_
    refine soundJudge.weaken (assertPairMulSub3SqrLinZero_sound env _ ar br ur kr
      qConst cBias va vb vu vk ha.2.2 hb.2.2 hu.2.2 hk.2.2) fun _ hrest m hmem => ?_
    simp only [pairModList, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · simpa [modVal] using hm
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertPairMulSub3SqrLinZero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : PairVec ws)
      (qConst : ℕ) (cBias va vb vu vk : ℤ),
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      PairRepresents env.toEnvironment u vu → PairRepresents env.toEnvironment k vk →
      va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias = 0 →
      completeJudge env (assertPairMulSub3SqrLinZero hws a b u k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, .cons bm bf br, .cons um uf ur, .cons km kf kr,
      qConst, cBias, va, vb, vu, vk, ha, hb, hu, hk, hzero => by
    refine completeJudge.bind (assertMersMulSub3SqrLinZero_complete env (hws w (List.mem_cons_self ..))
      am bm um km qConst cBias va vb vu vk ha.1 hb.1 hu.1 hk.1 hzero) fun _ _ => ?_
    refine completeJudge.bind (assertFermMulSub3SqrLinZero_complete env (hws w (List.mem_cons_self ..))
      af bf uf kf qConst cBias va vb vu vk ha.2.1 hb.2.1 hu.2.1 hk.2.1 hzero) fun _ _ => ?_
    exact assertPairMulSub3SqrLinZero_complete env _ ar br ur kr
      qConst cBias va vb vu vk ha.2.2 hb.2.2 hu.2.2 hk.2.2 hzero

def assertFermVecMulSub3SqrLinZero : {ws : List ℕ} → AllGe2 ws →
    FermVec ws → FermVec ws → FermVec ws → FermVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: ws, hws, a, b, u, k, qConst, cBias => do
    assertFermMulSub3SqrLinZero (hws w (List.mem_cons_self ..))
      (fermHead a) (fermHead b) (fermHead u) (fermHead k) qConst cBias
    assertFermVecMulSub3SqrLinZero (fun z hz => hws z (List.mem_cons_of_mem w hz))
      (fermTail a) (fermTail b) (fermTail u) (fermTail k) qConst cBias

def assertFermVecMulSub3SqrLinZeroCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertFermMulSub3SqrLinZeroCost w qConst cBias +
    assertFermVecMulSub3SqrLinZeroCost ws qConst cBias

def assertFermVecMulSub3SqrLinZeroElab : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qConst, cBias =>
    assertFermMulSub3SqrLinZeroElab w qConst cBias +
    assertFermVecMulSub3SqrLinZeroElab ws qConst cBias

theorem assertFermVecMulSub3SqrLinZero_cost : ∀ {ws : List ℕ} (hws : AllGe2 ws)
    (a b u k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertFermVecMulSub3SqrLinZero hws a b u k qConst cBias)
      (assertFermVecMulSub3SqrLinZeroCost ws qConst cBias)
  | [], _, _, _, _, _, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, a, b, u, k, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertFermMulSub3SqrLinZero_cost (hws w (List.mem_cons_self ..)) _ _ _ _ qConst cBias) fun _ =>
       assertFermVecMulSub3SqrLinZero_cost _ (fermTail a) (fermTail b) (fermTail u) (fermTail k) qConst cBias)
      (by simp [assertFermVecMulSub3SqrLinZeroCost])

theorem assertFermVecMulSub3SqrLinZero_elab : ∀ {ws : List ℕ} (hws : AllGe2 ws)
    (a b u k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertFermVecMulSub3SqrLinZero hws a b u k qConst cBias)
      (assertFermVecMulSub3SqrLinZeroElab ws qConst cBias)
  | [], _, _, _, _, _, _, _ => ElabSpec.pure _
  | w :: ws, hws, a, b, u, k, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertFermMulSub3SqrLinZero_elab (hws w (List.mem_cons_self ..)) _ _ _ _ qConst cBias) fun _ =>
       assertFermVecMulSub3SqrLinZero_elab _ (fermTail a) (fermTail b) (fermTail u) (fermTail k) qConst cBias)
      (by simp [assertFermVecMulSub3SqrLinZeroElab])

theorem assertFermVecMulSub3SqrLinZero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → FermAffine a) → (aff → FermAffine b) → (aff → FermAffine u) → (aff → FermAffine k) →
      Checked aff (assertFermVecMulSub3SqrLinZero hws a b u k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons uf ur, .cons kf kr, qConst, cBias, ha, hb, hu, hk =>
    Checked.bind (assertFermMulSub3SqrLinZero_checked (hws w (List.mem_cons_self ..)) af bf uf kf qConst cBias
      (fun h => (ha h).1) (fun h => (hb h).1) (fun h => (hu h).1) (fun h => (hk h).1)) fun _ _ =>
    assertFermVecMulSub3SqrLinZero_checked _ ar br ur kr qConst cBias
      (fun h => (ha h).2) (fun h => (hb h).2) (fun h => (hu h).2) (fun h => (hk h).2)

theorem assertFermVecMulSub3SqrLinZero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : FermVec ws) (qConst : ℕ) (cBias : ℤ),
      FermReads n a → FermReads n b → FermReads n u → FermReads n k →
      Safe n (assertFermVecMulSub3SqrLinZero hws a b u k qConst cBias) (fun _ _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons uf ur, .cons kf kr, qConst, cBias, ha, hb, hu, hk => by
    refine Safe.bind (assertFermMulSub3SqrLinZero_safe (hws w (List.mem_cons_self ..)) af bf uf kf qConst cBias
      ha.1 hb.1 hu.1 hk.1) fun _ hm1 _ _ => ?_
    exact assertFermVecMulSub3SqrLinZero_safe _ ar br ur kr qConst cBias
      (fermReads_mono hm1 ha.2) (fermReads_mono hm1 hb.2)
      (fermReads_mono hm1 hu.2) (fermReads_mono hm1 hk.2)

theorem assertFermVecMulSub3SqrLinZero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : FermVec ws)
      (qConst : ℕ) (cBias va vb vu vk : ℤ),
      FermRepresents env a va → FermRepresents env b vb →
      FermRepresents env u vu → FermRepresents env k vk →
      soundJudge env (assertFermVecMulSub3SqrLinZero hws a b u k qConst cBias)
        (fun _ => ∀ m ∈ fermModList ws,
          (m : ℤ) ∣ (va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias))
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, .cons af ar, .cons bf br, .cons uf ur, .cons kf kr,
      qConst, cBias, va, vb, vu, vk, ha, hb, hu, hk => by
    refine soundJudge.bind (assertFermMulSub3SqrLinZero_sound env (hws w (List.mem_cons_self ..))
      af bf uf kf qConst cBias va vb vu vk ha.1 hb.1 hu.1 hk.1) fun _ hf => ?_
    refine soundJudge.weaken (assertFermVecMulSub3SqrLinZero_sound env _ ar br ur kr
      qConst cBias va vb vu vk ha.2 hb.2 hu.2 hk.2) fun _ hrest m hmem => ?_
    simp only [fermModList, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simpa [modVal] using hf
    · exact hrest m hmem

theorem assertFermVecMulSub3SqrLinZero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllGe2 ws) (a b u k : FermVec ws)
      (qConst : ℕ) (cBias va vb vu vk : ℤ),
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      FermRepresents env.toEnvironment u vu → FermRepresents env.toEnvironment k vk →
      va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias = 0 →
      completeJudge env (assertFermVecMulSub3SqrLinZero hws a b u k qConst cBias) (fun _ => True)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, .cons bf br, .cons uf ur, .cons kf kr,
      qConst, cBias, va, vb, vu, vk, ha, hb, hu, hk, hzero => by
    refine completeJudge.bind (assertFermMulSub3SqrLinZero_complete env (hws w (List.mem_cons_self ..))
      af bf uf kf qConst cBias va vb vu vk ha.1 hb.1 hu.1 hk.1 hzero) fun _ _ => ?_
    exact assertFermVecMulSub3SqrLinZero_complete env _ ar br ur kr
      qConst cBias va vb vu vk ha.2 hb.2 hu.2 hk.2 hzero

def rnsAssertMulSub3SqrLinZero (a b u k : RnsVal) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let arows ← xorMulPow2Rows a.p2 b.p2
  let srows ← xorSqrPow2Rows u.p2
  let qNeg := negModConst .pow2 pow2W qConst
  let p2rows := arows ++ neg3SqrModRows .pow2 (by decide) srows ++ nafPow2Rows qNeg k.p2
  let p2bias := nafPow2Bias pow2W qNeg - neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) - cBias
  assertZeroModRows .pow2 pow2W_pos p2rows p2bias
  assertPairMulSub3SqrLinZero pairWs_ge2 a.pairs b.pairs u.pairs k.pairs qConst cBias
  assertFermVecMulSub3SqrLinZero fermWs_ge2 a.ferms b.ferms u.ferms k.ferms qConst cBias

def rnsAssertMulSub3SqrLinZeroCost (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pow2W qConst
  let nP2 := xorMulPow2RowCount pow2W + 2 * xorSqrPow2RowCount pow2W + nafPow2RowCount pow2W qNeg
  let p2bias := nafPow2Bias pow2W qNeg - neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) - cBias
  ⟨xorMulPow2Cost pow2W + xorSqrPow2Cost pow2W, xorMulPow2Cost pow2W + xorSqrPow2Cost pow2W⟩ +
  assertZeroModRowsCost .pow2 pow2W nP2 p2bias +
  assertPairMulSub3SqrLinZeroCost pairWs qConst cBias +
  assertFermVecMulSub3SqrLinZeroCost fermWs qConst cBias

def rnsAssertMulSub3SqrLinZeroElab (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pow2W qConst
  let nP2 := xorMulPow2RowCount pow2W + 2 * xorSqrPow2RowCount pow2W + nafPow2RowCount pow2W qNeg
  let p2bias := nafPow2Bias pow2W qNeg - neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) - cBias
  xorMulPow2Cost pow2W + xorSqrPow2Cost pow2W +
  assertZeroModRowsElab .pow2 pow2W nP2 p2bias +
  assertPairMulSub3SqrLinZeroElab pairWs qConst cBias +
  assertFermVecMulSub3SqrLinZeroElab fermWs qConst cBias

theorem rnsAssertMulSub3SqrLinZero_cost (a b u k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertMulSub3SqrLinZero a b u k qConst cBias)
      (rnsAssertMulSub3SqrLinZeroCost qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (xorMulPow2Rows_cost a.p2 b.p2) (xorMulPow2Rows_output_len a.p2 b.p2) fun arows hal =>
     costIs_bind_pred (xorSqrPow2Rows_cost u.p2) (xorSqrPow2Rows_output_len u.p2) fun srows hsl =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pow2W
       (xorMulPow2RowCount pow2W + 2 * xorSqrPow2RowCount pow2W +
         nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst))
       (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) -
         neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) - cBias))
       (assertZeroModRows_cost .pow2 pow2W_pos _ _)
       (by simp [hal, hsl, neg3SqrModRows_len, nafPow2Rows_len, add_assoc])) fun _ =>
     CostIs.bind (assertPairMulSub3SqrLinZero_cost pairWs_ge2 _ _ _ _ qConst cBias) fun _ =>
     assertFermVecMulSub3SqrLinZero_cost fermWs_ge2 _ _ _ _ qConst cBias)
    (by
      dsimp only [rnsAssertMulSub3SqrLinZeroCost]
      simp only [count_add_assoc]
      rw [← count_add_assoc ⟨xorMulPow2Cost pow2W, xorMulPow2Cost pow2W⟩ ⟨xorSqrPow2Cost pow2W, xorSqrPow2Cost pow2W⟩]
      rfl)

theorem rnsAssertMulSub3SqrLinZero_elab (a b u k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertMulSub3SqrLinZero a b u k qConst cBias)
      (rnsAssertMulSub3SqrLinZeroElab qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorMulPow2Rows_elab a.p2 b.p2) (xorMulPow2Rows_output_len a.p2 b.p2) fun arows hal =>
     elabSpec_bind_pred (xorSqrPow2Rows_elab u.p2) (xorSqrPow2Rows_output_len u.p2) fun srows hsl =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pow2W
       (xorMulPow2RowCount pow2W + 2 * xorSqrPow2RowCount pow2W +
         nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst))
       (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) -
         neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) - cBias))
       (assertZeroModRows_elab .pow2 pow2W_pos _ _)
       (by simp [hal, hsl, neg3SqrModRows_len, nafPow2Rows_len, add_assoc])) fun _ =>
     ElabSpec.bind (assertPairMulSub3SqrLinZero_elab pairWs_ge2 _ _ _ _ qConst cBias) fun _ =>
     assertFermVecMulSub3SqrLinZero_elab fermWs_ge2 _ _ _ _ qConst cBias)
    (by simp [rnsAssertMulSub3SqrLinZeroElab, add_assoc])

theorem rnsAssertMulSub3SqrLinZero_checked {aff : Prop} (a b u k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b)
    (hu : aff → RnsAffine u) (hk : aff → RnsAffine k) :
    Checked aff (rnsAssertMulSub3SqrLinZero a b u k qConst cBias) (fun _ => True) := by
  refine Checked.bind (xorMulPow2Rows_checked a.p2 b.p2 (fun h => (ha h).1) (fun h => (hb h).1)) fun arows har => ?_
  refine Checked.bind (xorSqrPow2Rows_checked u.p2 (fun h => (hu h).1)) fun srows hsr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 pow2W_pos _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx)
    · exact (har h).2 x hx
    · exact affine_neg3SqrModRows .pow2 (by decide) (fun y hy => (hsr h).2 y hy) x hx
    · exact affine_nafPow2Rows _ (hk h).1 x hx
  · refine Checked.bind (assertPairMulSub3SqrLinZero_checked pairWs_ge2 _ _ _ _ qConst cBias
      (fun h => (ha h).2.1) (fun h => (hb h).2.1) (fun h => (hu h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertFermVecMulSub3SqrLinZero_checked fermWs_ge2 _ _ _ _ qConst cBias
      (fun h => (ha h).2.2) (fun h => (hb h).2.2) (fun h => (hu h).2.2) (fun h => (hk h).2.2)

theorem rnsAssertMulSub3SqrLinZero_safe {n : ℕ} (a b u k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (ha : RnsReads n a) (hb : RnsReads n b) (hu : RnsReads n u) (hk : RnsReads n k) :
    Safe n (rnsAssertMulSub3SqrLinZero a b u k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (xorMulPow2Rows_safe a.p2 b.p2 ha.1 hb.1) fun _ hm1 arows har => ?_
  refine Safe.bind (xorSqrPow2Rows_safe u.p2 (fun i hi => (hu.1 i hi).mono hm1)) fun _ hm2 srows hsr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 pow2W_pos _ _ fun x hx => ?_) fun _ hm3 _ _ => ?_
  · simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx)
    · exact (har.2 x hx).mono hm2
    · exact reads_neg3SqrModRows .pow2 (by decide) hsr.2 x hx
    · exact reads_nafPow2Rows _ (fun i hi => (hk.1 i hi).mono (le_trans hm1 hm2)) x hx
  · have hm123 := le_trans (le_trans hm1 hm2) hm3
    refine Safe.bind (assertPairMulSub3SqrLinZero_safe pairWs_ge2 _ _ _ _ qConst cBias
      (pairReads_mono hm123 ha.2.1) (pairReads_mono hm123 hb.2.1)
      (pairReads_mono hm123 hu.2.1) (pairReads_mono hm123 hk.2.1)) fun _ hm4 _ _ => ?_
    have hm1234 := le_trans hm123 hm4
    exact assertFermVecMulSub3SqrLinZero_safe fermWs_ge2 _ _ _ _ qConst cBias
      (fermReads_mono hm1234 ha.2.2) (fermReads_mono hm1234 hb.2.2)
      (fermReads_mono hm1234 hu.2.2) (fermReads_mono hm1234 hk.2.2)

private theorem pow2_mul_sub_3sqr_congr (env : Environment K)
    {arows srows : List (Word pow2W)} {k : RnsVal} {qConst : ℕ} {cBias va vb vu vk : ℤ}
    (hsl : srows.length = xorSqrPow2RowCount pow2W)
    (har : listWordSum env arows ≡ va * vb [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hsr : listWordSum env srows ≡ vu * vu [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hk : RnsRepresents env k vk) :
    listWordSum env (arows ++ neg3SqrModRows .pow2 (by decide) srows ++
        nafPow2Rows (negModConst .pow2 pow2W qConst) k.p2) -
      (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) -
        neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) - cBias) ≡
      va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  simp only [listWordSum_append]
  have hneg := listWordSum_neg3SqrModRows env .pow2 (by decide) srows
  rw [hsl] at hneg
  have hs3 : listWordSum env (neg3SqrModRows .pow2 (by decide) srows) +
      neg3SqrModBias .pow2 (xorSqrPow2RowCount pow2W) ≡ -3 * (vu * vu) [ZMOD (modVal .pow2 pow2W : ℤ)] :=
    hneg.trans (hsr.mul_left (-3))
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pow2W qConst) k.p2).trans
    ((negModConst_mod .pow2 pow2W_pos qConst).mul hk.1)
  have h1 := ((har.add hs3).add hcm).sub_right (-cBias)
  convert h1 using 1 <;> ring

theorem rnsAssertMulSub3SqrLinZero_sound (env : Environment K) (a b u k : RnsVal)
    (qConst : ℕ) (cBias va vb vu vk : ℤ)
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb)
    (hu : RnsRepresents env u vu) (hk : RnsRepresents env k vk)
    (habs : 2 * |va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias| < (rnsLimit : ℤ)) :
    soundJudge env (rnsAssertMulSub3SqrLinZero a b u k qConst cBias)
      (fun _ => va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias = 0) := by
  refine soundJudge.bind (xorMulPow2Rows_sound env a.p2 b.p2) fun _ ⟨_, har⟩ => ?_
  refine soundJudge.bind (xorSqrPow2Rows_sound env u.p2) fun _ ⟨hsl, hsr⟩ => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env pow2W_pos _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairMulSub3SqrLinZero_sound env pairWs_ge2 _ _ _ _ qConst cBias va vb vu vk
    ha.2.1 hb.2.1 hu.2.1 hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecMulSub3SqrLinZero_sound env fermWs_ge2 _ _ _ _ qConst cBias va vb vu vk
    ha.2.2 hb.2.2 hu.2.2 hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique _ habs
  intro m hmem
  simp only [rnsModList, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp
      ((pow2_mul_sub_3sqr_congr env hsl (har.trans (ha.1.mul hb.1)) (hsr.trans (hu.1.mul hu.1)) hk).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertMulSub3SqrLinZero_complete (env : ProverEnvironment K) (a b u k : RnsVal)
    (qConst : ℕ) (cBias va vb vu vk : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb)
    (hu : RnsRepresents env.toEnvironment u vu) (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : va * vb - 3 * (vu * vu) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertMulSub3SqrLinZero a b u k qConst cBias) (fun _ => True) := by
  refine completeJudge.bind (xorMulPow2Rows_complete env a.p2 b.p2) fun _ ⟨_, har⟩ => ?_
  refine completeJudge.bind (xorSqrPow2Rows_complete env u.p2) fun _ ⟨hsl, hsr⟩ => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env pow2W_pos _ _ (by
    have hcon := pow2_mul_sub_3sqr_congr env.toEnvironment (qConst := qConst) (cBias := cBias) hsl
      (har.trans (ha.1.mul hb.1)) (hsr.trans (hu.1.mul hu.1)) hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairMulSub3SqrLinZero_complete env pairWs_ge2 _ _ _ _ qConst cBias va vb vu vk
    ha.2.1 hb.2.1 hu.2.1 hk.2.1 hzero) fun _ _ => ?_
  exact assertFermVecMulSub3SqrLinZero_complete env fermWs_ge2 _ _ _ _ qConst cBias va vb vu vk
    ha.2.2 hb.2.2 hu.2.2 hk.2.2 hzero


/-! ## 9. Specialized `lam^2 - (2 * x1 + x3) - qConst * k + cBias ≡ 0` (`rnsAssertSqrDblX3Zero`) -/

def assertPairSqrDblX3Zero : {ws : List ℕ} → AllGe2 ws →
    PairVec ws → PairVec ws → PairVec ws → PairVec ws → ℕ → ℤ → Circuit K Unit
  | [], _, _, _, _, _, _, _ => pure ()
  | w :: _, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias => do
    let hw2 : 2 ≤ w := hws w (List.mem_cons_self ..)
    let hw1 : 1 ≤ w := by omega
    assertMersQuadLinZero hw1 (some (lm, none)) [] [rotlWord 1 (by omega : 1 < w) xm, ym] km qConst cBias
    assertFermQuadLinZero hw1 (some (lf, none)) [] [xf, xf, yf] kf qConst cBias
    assertPairSqrDblX3Zero (fun u hu => hws u (List.mem_cons_of_mem w hu)) lr xr yr kr qConst cBias

def assertPairSqrDblX3ZeroCost : List ℕ → ℕ → ℤ → Count
  | [], _, _ => Count.zero
  | w :: ws, qConst, cBias =>
    assertMersQuadLinZeroCost w .sqr 0 2 qConst cBias +
    assertFermQuadLinZeroCost w .sqr 0 3 qConst cBias +
    assertPairSqrDblX3ZeroCost ws qConst cBias

def assertPairSqrDblX3ZeroElab : List ℕ → ℕ → ℤ → ℕ
  | [], _, _ => 0
  | w :: ws, qConst, cBias =>
    assertMersQuadLinZeroElab w .sqr 0 2 qConst cBias +
    assertFermQuadLinZeroElab w .sqr 0 3 qConst cBias +
    assertPairSqrDblX3ZeroElab ws qConst cBias

theorem assertPairSqrDblX3Zero_cost : ∀ {ws : List ℕ} (hws : AllGe2 ws)
    (lam x1 x3 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    CostIs (assertPairSqrDblX3Zero hws lam x1 x3 k qConst cBias)
      (assertPairSqrDblX3ZeroCost ws qConst cBias)
  | [], _, .nil, .nil, .nil, .nil, _, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias =>
    costIs_eq
      (CostIs.bind (assertMersQuadLinZero_cost (by have := hws w (List.mem_cons_self ..); omega)
        (some (lm, none)) [] [rotlWord 1 (by have := hws w (List.mem_cons_self ..); omega) xm, ym] km qConst cBias) fun _ =>
       CostIs.bind (assertFermQuadLinZero_cost (by have := hws w (List.mem_cons_self ..); omega)
        (some (lf, none)) [] [xf, xf, yf] kf qConst cBias) fun _ =>
       assertPairSqrDblX3Zero_cost _ lr xr yr kr qConst cBias)
      (by simp [assertPairSqrDblX3ZeroCost, mersQuadKind, count_add_assoc])

theorem assertPairSqrDblX3Zero_elab : ∀ {ws : List ℕ} (hws : AllGe2 ws)
    (lam x1 x3 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
    ElabSpec (assertPairSqrDblX3Zero hws lam x1 x3 k qConst cBias)
      (assertPairSqrDblX3ZeroElab ws qConst cBias)
  | [], _, .nil, .nil, .nil, .nil, _, _ => ElabSpec.pure _
  | w :: ws, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias =>
    ElabSpec.eq
      (ElabSpec.bind (assertMersQuadLinZero_elab (by have := hws w (List.mem_cons_self ..); omega)
        (some (lm, none)) [] [rotlWord 1 (by have := hws w (List.mem_cons_self ..); omega) xm, ym] km qConst cBias) fun _ =>
       ElabSpec.bind (assertFermQuadLinZero_elab (by have := hws w (List.mem_cons_self ..); omega)
        (some (lf, none)) [] [xf, xf, yf] kf qConst cBias) fun _ =>
       assertPairSqrDblX3Zero_elab _ lr xr yr kr qConst cBias)
      (by simp [assertPairSqrDblX3ZeroElab, mersQuadKind, add_assoc])

theorem assertPairSqrDblX3Zero_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllGe2 ws)
      (lam x1 x3 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      (aff → PairAffine lam) → (aff → PairAffine x1) →
      (aff → PairAffine x3) → (aff → PairAffine k) →
      Checked aff (assertPairSqrDblX3Zero hws lam x1 x3 k qConst cBias) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias, hlam, hx1, hx3, hk => by
    have hw2 : 2 ≤ w := hws w (List.mem_cons_self ..)
    refine Checked.bind (assertMersQuadLinZero_checked (by omega) (some (lm, none)) []
      [rotlWord 1 (by omega : 1 < w) xm, ym] km qConst cBias
      (fun h => (hlam h).1) (fun _ _ hx => by cases hx)
      (fun h z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact affine_rotlWord 1 (by omega) (hx1 h).1
        · exact (hx3 h).1)
      (fun h => (hk h).1)) fun _ _ => ?_
    refine Checked.bind (assertFermQuadLinZero_checked (by omega) (some (lf, none)) []
      [xf, xf, yf] kf qConst cBias
      (fun h => (hlam h).2.1) (fun _ _ hx => by cases hx)
      (fun h z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> first | exact (hx1 h).2.1 | exact (hx3 h).2.1)
      (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertPairSqrDblX3Zero_checked _ lr xr yr kr qConst cBias
      (fun h => (hlam h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx3 h).2.2) (fun h => (hk h).2.2)

theorem assertPairSqrDblX3Zero_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllGe2 ws)
      (lam x1 x3 k : PairVec ws) (qConst : ℕ) (cBias : ℤ),
      PairReads n lam → PairReads n x1 → PairReads n x3 → PairReads n k →
      Safe n (assertPairSqrDblX3Zero hws lam x1 x3 k qConst cBias) (fun _ _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias, hlam, hx1, hx3, hk => by
    have hw2 : 2 ≤ w := hws w (List.mem_cons_self ..)
    refine Safe.bind (assertMersQuadLinZero_safe (by omega) (some (lm, none)) []
      [rotlWord 1 (by omega : 1 < w) xm, ym] km qConst cBias
      hlam.1 (fun _ hx => by cases hx)
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact reads_rotlWord 1 (by omega) hx1.1
        · exact hx3.1)
      hk.1) fun _ hm1 _ _ => ?_
    refine Safe.bind (assertFermQuadLinZero_safe (by omega) (some (lf, none)) []
      [xf, xf, yf] kf qConst cBias
      (fun i hi => (hlam.2.1 i hi).mono hm1) (fun _ hx => by cases hx)
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;>
          first | exact fun i hi => (hx1.2.1 i hi).mono hm1 | exact fun i hi => (hx3.2.1 i hi).mono hm1)
      (fun i hi => (hk.2.1 i hi).mono hm1)) fun _ hm2 _ _ => ?_
    have hm12 := le_trans hm1 hm2
    exact assertPairSqrDblX3Zero_safe _ lr xr yr kr qConst cBias
      (pairReads_mono hm12 hlam.2.2) (pairReads_mono hm12 hx1.2.2)
      (pairReads_mono hm12 hx3.2.2) (pairReads_mono hm12 hk.2.2)

theorem assertPairSqrDblX3Zero_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllGe2 ws)
      (lam x1 x3 k : PairVec ws) (qConst : ℕ) (cBias vlam vx1 vx3 vk : ℤ),
      PairRepresents env lam vlam → PairRepresents env x1 vx1 →
      PairRepresents env x3 vx3 → PairRepresents env k vk →
      soundJudge env (assertPairSqrDblX3Zero hws lam x1 x3 k qConst cBias)
        (fun _ => ∀ m ∈ pairModList ws, (m : ℤ) ∣ (vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias))
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _ => soundJudge.pure _ fun _ hm => by cases hm
  | w :: ws, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias, vlam, vx1, vx3, vk, hlam, hx1, hx3, hk => by
    have hw2 : 2 ≤ w := hws w (List.mem_cons_self ..)
    have hrot : (wordVal env (rotlWord 1 (by omega : 1 < w) xm) : ℤ) ≡ 2 * vx1 [ZMOD (modVal .mers w : ℤ)] := by
      have h1 := wordVal_rotlWord_mod env 1 (by omega : 1 < w) xm
      simpa [pow_one] using h1.trans (Int.ModEq.mul_left 2 hx1.1)
    have hnm : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)])
        [rotlWord 1 (by omega : 1 < w) xm, ym] [2 * vx1, vx3] :=
      .cons hrot (.cons hx3.1 .nil)
    have hnf : List.Forall₂ (fun x v => (wordVal env x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)])
        [xf, xf, yf] [vx1, vx1, vx3] :=
      .cons hx1.2.1 (.cons hx1.2.1 (.cons hx3.2.1 .nil))
    refine soundJudge.bind (assertMersQuadLinZero_sound env (by omega) (some (lm, none)) []
      [rotlWord 1 (by omega : 1 < w) xm, ym] km qConst cBias (vlam * vlam) vk [] [2 * vx1, vx3]
      ⟨vlam, hlam.1, rfl⟩ .nil hnm hk.1) fun _ hm => ?_
    refine soundJudge.bind (assertFermQuadLinZero_sound env (by omega) (some (lf, none)) []
      [xf, xf, yf] kf qConst cBias (vlam * vlam) vk [] [vx1, vx1, vx3]
      ⟨vlam, hlam.2.1, rfl⟩ .nil hnf hk.2.1) fun _ hf => ?_
    refine soundJudge.weaken (assertPairSqrDblX3Zero_sound env _ lr xr yr kr qConst cBias vlam vx1 vx3 vk
      hlam.2.2 hx1.2.2 hx3.2.2 hk.2.2) fun _ hr m hmem => ?_
    simp only [pairModList, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · have hsum : ([2 * vx1, vx3] : List ℤ).sum = 2 * vx1 + vx3 := by simp
      have hnil : ([] : List ℤ).sum = 0 := rfl
      rw [hsum, hnil] at hm
      simpa [modVal, add_zero] using hm
    · have hsum : ([vx1, vx1, vx3] : List ℤ).sum = vx1 + (vx1 + vx3) := by simp
      have hnil : ([] : List ℤ).sum = 0 := rfl
      rw [hsum, hnil] at hf
      have hf' : (modVal .ferm w : ℤ) ∣ vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias := by
        convert hf using 2; ring
      simpa [modVal] using hf'
    · exact hr m hmem

theorem assertPairSqrDblX3Zero_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllGe2 ws)
      (lam x1 x3 k : PairVec ws) (qConst : ℕ) (cBias vlam vx1 vx3 vk : ℤ),
      PairRepresents env.toEnvironment lam vlam → PairRepresents env.toEnvironment x1 vx1 →
      PairRepresents env.toEnvironment x3 vx3 → PairRepresents env.toEnvironment k vk →
      vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias = 0 →
      completeJudge env (assertPairSqrDblX3Zero hws lam x1 x3 k qConst cBias) (fun _ => True)
  | [], _, .nil, .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons lm lf lr, .cons xm xf xr, .cons ym yf yr, .cons km kf kr, qConst, cBias, vlam, vx1, vx3, vk, hlam, hx1, hx3, hk, hzero => by
    have hw2 : 2 ≤ w := hws w (List.mem_cons_self ..)
    have hrot : (wordVal env.toEnvironment (rotlWord 1 (by omega : 1 < w) xm) : ℤ) ≡ 2 * vx1 [ZMOD (modVal .mers w : ℤ)] := by
      have h1 := wordVal_rotlWord_mod env.toEnvironment 1 (by omega : 1 < w) xm
      simpa [pow_one] using h1.trans (Int.ModEq.mul_left 2 hx1.1)
    have hnm : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .mers w : ℤ)])
        [rotlWord 1 (by omega : 1 < w) xm, ym] [2 * vx1, vx3] :=
      .cons hrot (.cons hx3.1 .nil)
    have hnf : List.Forall₂ (fun x v => (wordVal env.toEnvironment x : ℤ) ≡ v [ZMOD (modVal .ferm w : ℤ)])
        [xf, xf, yf] [vx1, vx1, vx3] :=
      .cons hx1.2.1 (.cons hx1.2.1 (.cons hx3.2.1 .nil))
    refine completeJudge.bind (assertMersQuadLinZero_complete env (by omega) (some (lm, none)) []
      [rotlWord 1 (by omega : 1 < w) xm, ym] km qConst cBias (vlam * vlam) vk [] [2 * vx1, vx3]
      ⟨vlam, hlam.1, rfl⟩ .nil hnm hk.1 (by simp only [List.sum_nil, List.sum_cons, add_zero]; linarith)) fun _ _ => ?_
    refine completeJudge.bind (assertFermQuadLinZero_complete env (by omega) (some (lf, none)) []
      [xf, xf, yf] kf qConst cBias (vlam * vlam) vk [] [vx1, vx1, vx3]
      ⟨vlam, hlam.2.1, rfl⟩ .nil hnf hk.2.1 (by simp only [List.sum_nil, List.sum_cons, add_zero]; linarith)) fun _ _ => ?_
    exact assertPairSqrDblX3Zero_complete env _ lr xr yr kr qConst cBias vlam vx1 vx3 vk
      hlam.2.2 hx1.2.2 hx3.2.2 hk.2.2 hzero

/-- Specialized zero-check for `lam^2 - (2 * x1 + x3) - qConst * k + cBias ≡ 0 (mod rnsLcm)`:
    uses zero-gate `shlTruncWord 1` on `pow2` and `rotlWord 1` on `mers` to eliminate one `x1` row. -/
def rnsAssertSqrDblX3Zero (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2Rows (.sqr lam)
  let qNeg := negModConst .pow2 pow2W qConst
  let p2rows := qrows ++ [shlTruncWord 1 x1.p2, x3.p2].map notWord ++ nafPow2Rows qNeg k.p2
  assertZeroModRows .pow2 pow2W_pos p2rows (nafPow2Bias pow2W qNeg - 2 - cBias)
  assertPairSqrDblX3Zero pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias
  assertFermVecQuadLinZero fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias

def rnsAssertSqrDblX3ZeroCost (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pow2W qConst
  let nP2 := quadPow2RowCount .sqr + 2 + nafPow2RowCount pow2W qNeg
  ⟨quadPow2Ands .sqr, quadPow2Ands .sqr⟩ +
  assertZeroModRowsCost .pow2 pow2W nP2 (nafPow2Bias pow2W qNeg - 2 - cBias) +
  assertPairSqrDblX3ZeroCost pairWs qConst cBias +
  assertFermVecQuadLinZeroCost fermWs .sqr 0 3 qConst cBias

def rnsAssertSqrDblX3ZeroElab (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pow2W qConst
  let nP2 := quadPow2RowCount .sqr + 2 + nafPow2RowCount pow2W qNeg
  quadPow2Ands .sqr +
  assertZeroModRowsElab .pow2 pow2W nP2 (nafPow2Bias pow2W qNeg - 2 - cBias) +
  assertPairSqrDblX3ZeroElab pairWs qConst cBias +
  assertFermVecQuadLinZeroElab fermWs .sqr 0 3 qConst cBias

theorem rnsAssertSqrDblX3Zero_cost (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertSqrDblX3Zero lam x1 x3 k qConst cBias)
      (rnsAssertSqrDblX3ZeroCost qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2Rows_cost (.sqr lam)) (quadPow2Rows_output_len (.sqr lam)) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pow2W
         (quadPow2RowCount (RnsQuad.sqr lam).kind + 2 + nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst))
         (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) - 2 - cBias))
       (assertZeroModRows_cost .pow2 pow2W_pos _ _)
       (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hql, nafPow2Rows_len])) fun _ =>
     CostIs.bind (assertPairSqrDblX3Zero_cost pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias) fun _ =>
     assertFermVecQuadLinZero_cost fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias)
    (by simp [rnsAssertSqrDblX3ZeroCost, RnsQuad.kind, FermQuad.kind, count_add_assoc, add_assoc])

theorem rnsAssertSqrDblX3Zero_elab (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertSqrDblX3Zero lam x1 x3 k qConst cBias)
      (rnsAssertSqrDblX3ZeroElab qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2Rows_elab (.sqr lam)) (quadPow2Rows_output_len (.sqr lam)) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pow2W
         (quadPow2RowCount (RnsQuad.sqr lam).kind + 2 + nafPow2RowCount pow2W (negModConst .pow2 pow2W qConst))
         (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) - 2 - cBias))
       (assertZeroModRows_elab .pow2 pow2W_pos _ _)
       (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hql, nafPow2Rows_len])) fun _ =>
     ElabSpec.bind (assertPairSqrDblX3Zero_elab pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias) fun _ =>
     assertFermVecQuadLinZero_elab fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias)
    (by simp [rnsAssertSqrDblX3ZeroElab, RnsQuad.kind, FermQuad.kind, add_assoc])

theorem rnsAssertSqrDblX3Zero_checked {aff : Prop} (lam x1 x3 k : RnsVal)
    (qConst : ℕ) (cBias : ℤ)
    (hlam : aff → RnsAffine lam) (hx1 : aff → RnsAffine x1)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k) :
    Checked aff (rnsAssertSqrDblX3Zero lam x1 x3 k qConst cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2Rows_checked (q := .sqr lam) hlam) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 pow2W_pos _ _ fun h z hz => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | ⟨y, hy, rfl⟩) | hz)
    · exact hqr h z hz
    · rcases hy with rfl | rfl
      · exact affine_notWord (affine_shlTruncWord 1 (hx1 h).1)
      · exact affine_notWord (hx3 h).1
    · exact affine_nafPow2Rows _ (hk h).1 z hz
  · refine Checked.bind (assertPairSqrDblX3Zero_checked pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias
      (fun h => (hlam h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx3 h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinZero_checked fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias
      (fun h => (hlam h).2.2) (fun _ _ hx => by cases hx)
      (fun h z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> first | exact (hx1 h).2.2 | exact (hx3 h).2.2)
      (fun h => (hk h).2.2)

theorem rnsAssertSqrDblX3Zero_safe {n : ℕ} (lam x1 x3 k : RnsVal)
    (qConst : ℕ) (cBias : ℤ)
    (hlam : RnsReads n lam) (hx1 : RnsReads n x1)
    (hx3 : RnsReads n x3) (hk : RnsReads n k) :
    Safe n (rnsAssertSqrDblX3Zero lam x1 x3 k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2Rows_safe (q := .sqr lam) hlam) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 pow2W_pos _ _ fun z hz => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | ⟨y, hy, rfl⟩) | hz)
    · exact hqr z hz
    · rcases hy with rfl | rfl
      · exact reads_notWord (reads_shlTruncWord 1 (fun i hi => (hx1.1 i hi).mono hm1))
      · exact reads_notWord (fun i hi => (hx3.1 i hi).mono hm1)
    · exact reads_nafPow2Rows _ (fun i hi => (hk.1 i hi).mono hm1) z hz
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairSqrDblX3Zero_safe pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias
      (pairReads_mono hm12 hlam.2.1) (pairReads_mono hm12 hx1.2.1)
      (pairReads_mono hm12 hx3.2.1) (pairReads_mono hm12 hk.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinZero_safe fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias
      (fermReads_mono hm123 hlam.2.2) (fun _ hx => by cases hx)
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;>
          first | exact fermReads_mono hm123 hx1.2.2 | exact fermReads_mono hm123 hx3.2.2)
      (fermReads_mono hm123 hk.2.2)

private theorem pow2_sqr_dbl_x3_congr (env : Environment K)
    {qrows : List (Word pow2W)} {x1 x3 k : RnsVal}
    {qConst : ℕ} {cBias vq vx1 vx3 vk : ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pow2W : ℤ)])
    (hx1 : RnsRepresents env x1 vx1) (hx3 : RnsRepresents env x3 vx3) (hk : RnsRepresents env k vk) :
    listWordSum env (qrows ++ [shlTruncWord 1 x1.p2, x3.p2].map notWord ++
        nafPow2Rows (negModConst .pow2 pow2W qConst) k.p2) -
        (nafPow2Bias pow2W (negModConst .pow2 pow2W qConst) - 2 - cBias) ≡
      vq - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  rw [listWordSum_append, listWordSum_append]
  have hshl : (wordVal env (shlTruncWord 1 x1.p2) : ℤ) ≡ 2 * vx1 [ZMOD (modVal .pow2 pow2W : ℤ)] := by
    have h1 := wordVal_shlTruncWord_mod env 1 (by have := pow2W_pos; omega : 1 ≤ pow2W) x1.p2
    rw [pow_one] at h1
    exact h1.trans (Int.ModEq.mul_left 2 hx1.1)
  have hneg := listWordSum_map_notWord_pow2 env [shlTruncWord 1 x1.p2, x3.p2] [2 * vx1, vx3]
    (.cons hshl (.cons hx3.1 .nil))
  have hlen : ([shlTruncWord 1 x1.p2, x3.p2] : List (Word pow2W)).length = 2 := rfl
  have hsum : ([2 * vx1, vx3] : List ℤ).sum = 2 * vx1 + vx3 := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
  rw [hlen, hsum] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pow2W qConst) k.p2).trans
    ((negModConst_mod .pow2 pow2W_pos qConst).mul hk.1)
  have h1 := ((hq.add hneg).add hcm).sub_right (-2 - cBias)
  convert h1 using 1 <;> ring

theorem rnsAssertSqrDblX3Zero_sound (env : Environment K) (lam x1 x3 k : RnsVal)
    (qConst : ℕ) (cBias vlam vx1 vx3 vk : ℤ)
    (hlam : RnsRepresents env lam vlam) (hx1 : RnsRepresents env x1 vx1)
    (hx3 : RnsRepresents env x3 vx3) (hk : RnsRepresents env k vk)
    (habs : 2 * |vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias| < (rnsLimit : ℤ)) :
    soundJudge env (rnsAssertSqrDblX3Zero lam x1 x3 k qConst cBias)
      (fun _ => vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias = 0) := by
  refine soundJudge.bind (quadPow2Rows_sound env (q := .sqr lam) ⟨vlam, hlam, rfl⟩) fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env pow2W_pos _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairSqrDblX3Zero_sound env pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs
    qConst cBias vlam vx1 vx3 vk hlam.2.1 hx1.2.1 hx3.2.1 hk.2.1) fun _ hpair => ?_
  have hnf : List.Forall₂ (FermRepresents env) [x1.ferms, x1.ferms, x3.ferms] [vx1, vx1, vx3] :=
    .cons hx1.2.2 (.cons hx1.2.2 (.cons hx3.2.2 .nil))
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr lam.ferms) []
    [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias (vlam * vlam) vk [] [vx1, vx1, vx3]
    ⟨vlam, hlam.2.2, rfl⟩ .nil hnf hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique _ habs
  intro m hmem
  simp only [rnsModList, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_sqr_dbl_x3_congr env hqr hx1 hx3 hk).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · convert hferm m hmem using 1
    simp only [List.sum_nil, List.sum_cons, add_zero]; ring

theorem rnsAssertSqrDblX3Zero_complete (env : ProverEnvironment K) (lam x1 x3 k : RnsVal)
    (qConst : ℕ) (cBias vlam vx1 vx3 vk : ℤ)
    (hlam : RnsRepresents env.toEnvironment lam vlam) (hx1 : RnsRepresents env.toEnvironment x1 vx1)
    (hx3 : RnsRepresents env.toEnvironment x3 vx3) (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertSqrDblX3Zero lam x1 x3 k qConst cBias) (fun _ => True) := by
  refine completeJudge.bind (quadPow2Rows_complete env (q := .sqr lam) ⟨vlam, hlam, rfl⟩) fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env pow2W_pos _ _ (by
    have hcon := pow2_sqr_dbl_x3_congr env.toEnvironment (qConst := qConst) (cBias := cBias) hqr hx1 hx3 hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairSqrDblX3Zero_complete env pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs
    qConst cBias vlam vx1 vx3 vk hlam.2.1 hx1.2.1 hx3.2.1 hk.2.1 hzero) fun _ _ => ?_
  have hnf : List.Forall₂ (FermRepresents env.toEnvironment) [x1.ferms, x1.ferms, x3.ferms] [vx1, vx1, vx3] :=
    .cons hx1.2.2 (.cons hx1.2.2 (.cons hx3.2.2 .nil))
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr lam.ferms) []
    [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias (vlam * vlam) vk [] [vx1, vx1, vx3]
    ⟨vlam, hlam.2.2, rfl⟩ .nil hnf hk.2.2 (by simp only [List.sum_nil, List.sum_cons, add_zero]; linarith)

/-! ## Per-equation `pow2W` truncation (`rnsAssertQuadLinZeroP2`) -/

def rnsModListTrunc (pw : ℕ) : List ℕ :=
  2 ^ pw :: (pairModList pairWs ++ fermModList fermWs)

def rnsLcmTrunc (pw : ℕ) : ℕ := listLcm (rnsModListTrunc pw)

/-- A multiple of L is zero if twice its absolute value is below 2L. -/
def rnsLimitTrunc (pw : ℕ) : ℕ := 2 * rnsLcmTrunc pw

theorem rnsCRT_unique_trunc (pw : ℕ) (x : ℤ) (habs : 2 * |x| < (rnsLimitTrunc pw : ℤ))
    (hmods : ∀ m ∈ rnsModListTrunc pw, (m : ℤ) ∣ x) : x = 0 := by
  have hdvd_nat : rnsLcmTrunc pw ∣ x.natAbs := by
    apply listLcm_dvd_of_forall
    intro m hm
    exact Int.ofNat_dvd_left.mp (hmods m hm)
  by_contra hne
  have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hne
  have hle : rnsLcmTrunc pw ≤ x.natAbs := Nat.le_of_dvd hpos hdvd_nat
  simp only [rnsLimitTrunc, Nat.cast_mul, Nat.cast_ofNat] at habs
  have hle_z : (rnsLcmTrunc pw : ℤ) ≤ |x| := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hle
  have hnonneg : 0 ≤ |x| := abs_nonneg x
  linarith

def truncPow2 {pw : ℕ} (_hle : pw ≤ pow2W) (x : Word pow2W) : Word pw :=
  GF2RnsOps.sliceWord 0 pw x

theorem affine_truncPow2 {pw : ℕ} (hle : pw ≤ pow2W) {x : Word pow2W} (hx : GF2Core.AffineW x) :
    GF2Core.AffineW (truncPow2 hle x) := by
  intro i hi
  simp only [truncPow2, GF2RnsOps.sliceWord, Vector.getElem_ofFn, zero_add]
  have hi' : i < pow2W := by omega
  simp only [Vector.getElem?_eq_getElem, hi', ↓reduceDIte, Option.getD_some]
  exact hx i hi'

theorem reads_truncPow2 {n pw : ℕ} (hle : pw ≤ pow2W) {x : Word pow2W} (hx : ReadsW n x) :
    ReadsW n (truncPow2 hle x) := by
  intro i hi
  simp only [truncPow2, GF2RnsOps.sliceWord, Vector.getElem_ofFn, zero_add]
  have hi' : i < pow2W := by omega
  simp only [Vector.getElem?_eq_getElem, hi', ↓reduceDIte, Option.getD_some]
  exact hx i hi'

private theorem wordVal_truncPow2_eq (env : Environment K) {pw : ℕ} (hle : pw ≤ pow2W)
    (x : Word pow2W) :
    wordVal env (truncPow2 hle x) = wordVal env x % 2 ^ pw := by
  have hcast : ∀ (n : ℕ) (w : Word n),
      wordVal env w = ∑ i ∈ Finset.range n, ((w[i]?.getD 0).eval env).val * 2 ^ i := fun n w => by
    unfold wordVal Challenge.F2Bits.toNat Challenge.F2Bits.wordAt
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n := Finset.mem_range.mp hj
    simp only [mul_zero, zero_add, Challenge.F2Bits.bitAt, Vector.getElem?_eq_getElem,
      hj', ↓reduceDIte, Option.getD_some, Vector.getElem_map]
  rw [hcast, hcast]
  let f : ℕ → ℕ := fun i => ((x[i]?.getD 0).eval env).val * 2 ^ i
  have hsplit : ∑ i ∈ Finset.range pow2W, f i =
      (∑ i ∈ Finset.range pw, f i) +
      2 ^ pw * (∑ i ∈ Finset.range (pow2W - pw), ((x[pw + i]?.getD 0).eval env).val * 2 ^ i) := by
    have heq : pw + (pow2W - pw) = pow2W := by omega
    have hadd := Finset.sum_range_add f pw (pow2W - pw)
    rw [heq] at hadd
    rw [hadd, Finset.mul_sum]
    apply congrArg ((∑ i ∈ Finset.range pw, f i) + ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]; rw [pow_add]; ring
  have hsame : ∑ i ∈ Finset.range pw, (((truncPow2 hle x)[i]?.getD 0).eval env).val * 2 ^ i =
      ∑ i ∈ Finset.range pw, f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < pw := Finset.mem_range.mp hi
    have hpw' : i < pow2W := by omega
    dsimp only [f]
    simp only [truncPow2, GF2RnsOps.sliceWord, Vector.getElem?_eq_getElem, hi', hpw',
      ↓reduceDIte, Option.getD_some, Vector.getElem_ofFn, zero_add]
  have hlt : ∑ i ∈ Finset.range pw, f i < 2 ^ pw := by
    rw [← hsame, ← hcast]; exact wordVal_lt env _
  rw [hsame, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem wordVal_truncPow2_mod (env : Environment K) {pw : ℕ} (hle : pw ≤ pow2W)
    (x : Word pow2W) {v : ℤ}
    (h : (wordVal env x : ℤ) ≡ v [ZMOD (2 ^ pow2W : ℤ)]) :
    (wordVal env (truncPow2 hle x) : ℤ) ≡ v [ZMOD (2 ^ pw : ℤ)] := by
  have hdvd : (2 ^ pw : ℤ) ∣ (2 ^ pow2W : ℤ) := by exact_mod_cast Nat.pow_dvd_pow 2 hle
  have h1 : (wordVal env (truncPow2 hle x) : ℤ) ≡ (wordVal env x : ℤ) [ZMOD (2 ^ pw : ℤ)] := by
    rw [wordVal_truncPow2_eq env hle x]
    have hdiv := Nat.div_add_mod (wordVal env x) (2 ^ pw)
    have hdivZ : (2 ^ pw : ℤ) * (wordVal env x / 2 ^ pw : ℕ) + (wordVal env x % 2 ^ pw : ℕ) =
        (wordVal env x : ℤ) := by exact_mod_cast hdiv
    exact Int.modEq_iff_dvd.mpr ⟨(wordVal env x / 2 ^ pw : ℕ), by linarith⟩
  exact h1.trans (Int.ModEq.of_dvd hdvd h)

def quadPow2RowsP2 {pw : ℕ} (hle : pw ≤ pow2W) : RnsQuad → Circuit K (List (Word pw))
  | .empty => pure []
  | .mul a b => xorMulPow2Rows (truncPow2 hle a.p2) (truncPow2 hle b.p2)
  | .sqr a => xorSqrPow2Rows (truncPow2 hle a.p2)

def quadPow2RowCountP2 (pw : ℕ) : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => xorMulPow2RowCount pw
  | .sqr => xorSqrPow2RowCount pw

def quadPow2AndsP2 (pw : ℕ) : RnsQuadKind → ℕ
  | .empty => 0
  | .mul => xorMulPow2Cost pw
  | .sqr => xorSqrPow2Cost pw

theorem quadPow2RowsP2_cost {pw : ℕ} (hle : pw ≤ pow2W) (q : RnsQuad) :
    CostIs (quadPow2RowsP2 hle q) ⟨quadPow2AndsP2 pw q.kind, quadPow2AndsP2 pw q.kind⟩ := by
  cases q with
  | empty => exact CostIs.pure []
  | mul a b => exact xorMulPow2Rows_cost (truncPow2 hle a.p2) (truncPow2 hle b.p2)
  | sqr a => exact xorSqrPow2Rows_cost (truncPow2 hle a.p2)

theorem quadPow2RowsP2_elab {pw : ℕ} (hle : pw ≤ pow2W) (q : RnsQuad) :
    ElabSpec (quadPow2RowsP2 hle q) (quadPow2AndsP2 pw q.kind) := by
  cases q with
  | empty => exact ElabSpec.pure []
  | mul a b => exact xorMulPow2Rows_elab (truncPow2 hle a.p2) (truncPow2 hle b.p2)
  | sqr a => exact xorSqrPow2Rows_elab (truncPow2 hle a.p2)

theorem quadPow2RowsP2_output_len {pw : ℕ} (hle : pw ≤ pow2W) (q : RnsQuad) (n : ℕ) :
    ((quadPow2RowsP2 hle q).output n).length = quadPow2RowCountP2 pw q.kind := by
  cases q with
  | empty => rfl
  | mul a b => exact xorMulPow2Rows_output_len (truncPow2 hle a.p2) (truncPow2 hle b.p2) n
  | sqr a => exact xorSqrPow2Rows_output_len (truncPow2 hle a.p2) n

theorem quadPow2RowsP2_checked {aff : Prop} {pw : ℕ} (hle : pw ≤ pow2W) (q : RnsQuad)
    (hq : aff → RnsQuadAffine q) :
    Checked aff (quadPow2RowsP2 hle q) (fun rs => ∀ x ∈ rs, GF2Core.AffineW x) := by
  cases q with
  | empty => exact Checked.pure [] fun _ _ hx => by cases hx
  | mul a b =>
      exact Checked.weaken (xorMulPow2Rows_checked _ _ (fun h => affine_truncPow2 hle (hq h).1.1)
        (fun h => affine_truncPow2 hle (hq h).2.1)) fun _ hrs => hrs.2
  | sqr a =>
      exact Checked.weaken (xorSqrPow2Rows_checked _ (fun h => affine_truncPow2 hle (hq h).1)) fun _ hrs => hrs.2

theorem quadPow2RowsP2_safe {n pw : ℕ} (hle : pw ≤ pow2W) (q : RnsQuad) (hq : RnsQuadReads n q) :
    Safe n (quadPow2RowsP2 hle q) (fun m' rs => ∀ x ∈ rs, ReadsW m' x) := by
  cases q with
  | empty => exact Safe.pure [] fun _ _ _ hx => by cases hx
  | mul a b =>
      exact Safe.weaken (xorMulPow2Rows_safe _ _ (reads_truncPow2 hle hq.1.1) (reads_truncPow2 hle hq.2.1))
        fun _ _ hrs => hrs.2
  | sqr a =>
      exact Safe.weaken (xorSqrPow2Rows_safe _ (reads_truncPow2 hle hq.1)) fun _ _ hrs => hrs.2

private theorem pow2_quad_lin_congr_trunc (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {pos neg : List RnsVal} {k : RnsVal}
    {qConst : ℕ} {cBias vq vk : ℤ} {vpos vneg : List ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hp : List.Forall₂ (RnsRepresents env) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env) neg vneg)
    (hk : RnsRepresents env k vk) :
    listWordSum env (qrows ++ pos.map (fun x => truncPow2 hle x.p2) ++
        neg.map (fun x => notWord (truncPow2 hle x.p2)) ++
        nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)) -
      (nafPow2Bias pw (negModConst .pow2 pw qConst) - (neg.length : ℤ) - cBias) ≡
      vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  simp only [listWordSum_append]
  have hpos := listWordSum_pos_mod .pow2 env (pos.map (fun x => truncPow2 hle x.p2)) vpos
    (forall2_map_left (hp.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  have hneg_map : neg.map (fun x => notWord (truncPow2 hle x.p2)) =
      (neg.map (fun x => truncPow2 hle x.p2)).map notWord := by rw [List.map_map]; rfl
  have hneg := listWordSum_map_notWord_pow2 env (neg.map (fun x => truncPow2 hle x.p2)) vneg
    (forall2_map_left (hn.imp fun {_ _} h => wordVal_truncPow2_mod env hle _ h.1))
  rw [← hneg_map, List.length_map] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk.1))
  have h1 := (((hq.add hpos).add hneg).add hcm).sub_right (-(neg.length : ℤ) - cBias)
  convert h1 using 1 <;> ring

/-- Assert `quad + Σ pos - Σ neg - qConst * k + cBias ≡ 0 (mod rnsLcmTrunc pw)` across all 27 moduli,
    truncating the `2^pow2W` modulus down to `2^pw` for zero extra gates. -/
def rnsAssertQuadLinZeroP2 {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2RowsP2 hle q
  let qNeg := negModConst .pow2 pw qConst
  let p2rows := qrows ++ pos.map (fun x => truncPow2 hle x.p2) ++
    neg.map (fun x => notWord (truncPow2 hle x.p2)) ++ nafPow2Rows qNeg (truncPow2 hle k.p2)
  assertZeroModRows .pow2 hpw p2rows (nafPow2Bias pw qNeg - (neg.length : ℤ) - cBias)
  assertPairQuadLinZero pairWs_pos q.toPair (pos.map (·.pairs)) (neg.map (·.pairs)) k.pairs qConst cBias
  assertFermVecQuadLinZero fermWs_pos q.toFerm (pos.map (·.ferms)) (neg.map (·.ferms)) k.ferms qConst cBias

def rnsAssertQuadLinZeroP2Cost (pw : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pw qConst
  let nP2 := quadPow2RowCountP2 pw qk + nPos + nNeg + nafPow2RowCount pw qNeg
  ⟨quadPow2AndsP2 pw qk, quadPow2AndsP2 pw qk⟩ +
  assertZeroModRowsCost .pow2 pw nP2 (nafPow2Bias pw qNeg - (nNeg : ℤ) - cBias) +
  assertPairQuadLinZeroCost pairWs qk nPos nNeg qConst cBias +
  assertFermVecQuadLinZeroCost fermWs qk nPos nNeg qConst cBias

def rnsAssertQuadLinZeroP2Elab (pw : ℕ) (qk : RnsQuadKind) (nPos nNeg qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pw qConst
  let nP2 := quadPow2RowCountP2 pw qk + nPos + nNeg + nafPow2RowCount pw qNeg
  quadPow2AndsP2 pw qk +
  assertZeroModRowsElab .pow2 pw nP2 (nafPow2Bias pw qNeg - (nNeg : ℤ) - cBias) +
  assertPairQuadLinZeroElab pairWs qk nPos nNeg qConst cBias +
  assertFermVecQuadLinZeroElab fermWs qk nPos nNeg qConst cBias

theorem rnsAssertQuadLinZeroP2_cost {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinZeroP2 hpw hle q pos neg k qConst cBias)
      (rnsAssertQuadLinZeroP2Cost pw q.kind pos.length neg.length qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2RowsP2_cost hle q) (quadPow2RowsP2_output_len hle q) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pw (quadPow2RowCountP2 pw q.kind + pos.length + neg.length + nafPow2RowCount pw (negModConst .pow2 pw qConst)) (nafPow2Bias pw (negModConst .pow2 pw qConst) - (neg.length : ℤ) - cBias)) (assertZeroModRows_cost .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     CostIs.bind (assertPairQuadLinZero_cost pairWs_pos q.toPair _ _ _ qConst cBias) fun _ =>
     assertFermVecQuadLinZero_cost fermWs_pos q.toFerm _ _ _ qConst cBias)
    (by simp [rnsAssertQuadLinZeroP2Cost, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, count_add_assoc, add_assoc])

theorem rnsAssertQuadLinZeroP2_elab {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinZeroP2 hpw hle q pos neg k qConst cBias)
      (rnsAssertQuadLinZeroP2Elab pw q.kind pos.length neg.length qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2RowsP2_elab hle q) (quadPow2RowsP2_output_len hle q) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pw (quadPow2RowCountP2 pw q.kind + pos.length + neg.length + nafPow2RowCount pw (negModConst .pow2 pw qConst)) (nafPow2Bias pw (negModConst .pow2 pw qConst) - (neg.length : ℤ) - cBias)) (assertZeroModRows_elab .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     ElabSpec.bind (assertPairQuadLinZero_elab pairWs_pos q.toPair _ _ _ qConst cBias) fun _ =>
     assertFermVecQuadLinZero_elab fermWs_pos q.toFerm _ _ _ qConst cBias)
    (by simp [rnsAssertQuadLinZeroP2Elab, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, add_assoc])

theorem rnsAssertQuadLinZeroP2_checked {aff : Prop} {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (hq : aff → RnsQuadAffine q) (hpos : aff → ∀ x ∈ pos, RnsAffine x)
    (hneg : aff → ∀ x ∈ neg, RnsAffine x) (hk : aff → RnsAffine k) :
    Checked aff (rnsAssertQuadLinZeroP2 hpw hle q pos neg k qConst cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2RowsP2_checked hle q hq) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 hpw _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hqr h x hx
    · exact affine_truncPow2 hle (hpos h y hy).1
    · exact affine_notWord (affine_truncPow2 hle (hneg h y hy).1)
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hk h).1) x hx
  · refine Checked.bind (assertPairQuadLinZero_checked pairWs_pos q.toPair _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => exact (hq h).2.1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hpos h y hy).2.1)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hneg h y hy).2.1)
      (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinZero_checked fermWs_pos q.toFerm _ _ _ qConst cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => exact (hq h).2.2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hpos h y hy).2.2)
      (fun h x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hneg h y hy).2.2)
      (fun h => (hk h).2.2)

theorem rnsAssertQuadLinZeroP2_safe {n pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (hq : RnsQuadReads n q) (hpos : ∀ x ∈ pos, RnsReads n x)
    (hneg : ∀ x ∈ neg, RnsReads n x) (hk : RnsReads n k) :
    Safe n (rnsAssertQuadLinZeroP2 hpw hle q pos neg k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2RowsP2_safe hle q hq) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 hpw _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map] at hx
    rcases hx with (((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | hx)
    · exact hqr x hx
    · exact fun i hi => (reads_truncPow2 hle (hpos y hy).1 i hi).mono hm1
    · exact reads_notWord (fun i hi => (reads_truncPow2 hle (hneg y hy).1 i hi).mono hm1)
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hk.1 i hi).mono hm1) x hx
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinZero_safe pairWs_pos q.toPair _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨pairReads_mono hm12 hq.1.2.1, pairReads_mono hm12 hq.2.2.1⟩ | sqr a => exact pairReads_mono hm12 hq.2.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact pairReads_mono hm12 (hpos y hy).2.1)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact pairReads_mono hm12 (hneg y hy).2.1)
      (pairReads_mono hm12 hk.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinZero_safe fermWs_pos q.toFerm _ _ _ qConst cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨fermReads_mono hm123 hq.1.2.2, fermReads_mono hm123 hq.2.2.2⟩ | sqr a => exact fermReads_mono hm123 hq.2.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact fermReads_mono hm123 (hpos y hy).2.2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact fermReads_mono hm123 (hneg y hy).2.2)
      (fermReads_mono hm123 hk.2.2)

theorem rnsAssertQuadLinZeroP2_sound (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal)
    (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : RnsQuadRepresents env q vq)
    (hp : List.Forall₂ (RnsRepresents env) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env) neg vneg)
    (hk : RnsRepresents env k vk)
    (habs : 2 * |vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias| < (rnsLimitTrunc pw : ℤ)) :
    soundJudge env (rnsAssertQuadLinZeroP2 hpw hle q pos neg k qConst cBias)
      (fun _ => vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) := by
  have hqP2 : soundJudge env (quadPow2RowsP2 hle q)
      (fun qrows => listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)]) := by
    cases q with
    | empty => subst hq; exact soundJudge.pure [] (by simp [listWordSum])
    | mul a b =>
        rcases hq with ⟨va, vb, ha, hb, rfl⟩
        exact soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle b.p2 hb.1))
    | sqr a =>
        rcases hq with ⟨va, ha, rfl⟩
        exact soundJudge.weaken (xorSqrPow2Rows_sound env (truncPow2 hle a.p2)) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle a.p2 ha.1))
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env hpw _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinZero_sound env pairWs_pos q.toPair _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.1))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.1)) hk.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos q.toFerm _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.2))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.2)) hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique_trunc pw _ habs
  intro m hmem
  simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_quad_lin_congr_trunc env hpw hle hqr hp hn hk).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinZeroP2_complete (env : ProverEnvironment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (pos neg : List RnsVal) (k : RnsVal) (qConst : ℕ) (cBias vq vk : ℤ) (vpos vneg : List ℤ)
    (hq : RnsQuadRepresents env.toEnvironment q vq)
    (hp : List.Forall₂ (RnsRepresents env.toEnvironment) pos vpos)
    (hn : List.Forall₂ (RnsRepresents env.toEnvironment) neg vneg)
    (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : vq + vpos.sum - vneg.sum - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertQuadLinZeroP2 hpw hle q pos neg k qConst cBias) (fun _ => True) := by
  let E := env.toEnvironment
  have hqP2 : completeJudge env (quadPow2RowsP2 hle q)
      (fun qrows => listWordSum E qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)]) := by
    cases q with
    | empty => subst hq; exact completeJudge.pure [] (by simp [listWordSum])
    | mul a b =>
        rcases hq with ⟨va, vb, ha, hb, rfl⟩
        exact completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle b.p2 hb.1))
    | sqr a =>
        rcases hq with ⟨va, ha, rfl⟩
        exact completeJudge.weaken (xorSqrPow2Rows_complete env (truncPow2 hle a.p2)) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle a.p2 ha.1))
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env hpw _ _ (by
    have hcon := pow2_quad_lin_congr_trunc E hpw hle (qConst := qConst) (cBias := cBias) hqr hp hn hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinZero_complete env pairWs_pos q.toPair _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.1))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.1)) hk.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinZero_complete env fermWs_pos q.toFerm _ _ _ qConst cBias vq vk vpos vneg
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    (forall2_map_left (hp.imp fun {_ _} h => h.2.2))
    (forall2_map_left (hn.imp fun {_ _} h => h.2.2)) hk.2.2 hzero

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc32_gt : 10 * 2 ^ 508 < rnsLimitTrunc 32 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc31_gt : 5 * 2 ^ 508 < rnsLimitTrunc 31 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc31_gt6 : 6 * 2 ^ 508 < rnsLimitTrunc 31 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num


private theorem pow2_quad_lin_neg2c_congr_trunc (env : Environment K) {pw : ℕ}
    (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {k x1 x2 : RnsVal}
    {qConst c1 c2 : ℕ} {cBias vq vk vx1 vx2 : ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hk : RnsRepresents env k vk) (hx1 : RnsRepresents env x1 vx1) (hx2 : RnsRepresents env x2 vx2) :
    listWordSum env (qrows ++ nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2) ++
        nafPow2Rows (negModConst .pow2 pw c1) (truncPow2 hle x1.p2) ++
        nafPow2Rows (negModConst .pow2 pw c2) (truncPow2 hle x2.p2)) -
      (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw c1) +
        nafPow2Bias pw (negModConst .pow2 pw c2) - cBias) ≡
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  simp only [listWordSum_append]
  have hcm0 := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle _ hk.1))
  have hcm1 := (listWordSum_nafPow2Rows env (negModConst .pow2 pw c1) (truncPow2 hle x1.p2)).trans
    ((negModConst_mod .pow2 hpw c1).mul (wordVal_truncPow2_mod env hle _ hx1.1))
  have hcm2 := (listWordSum_nafPow2Rows env (negModConst .pow2 pw c2) (truncPow2 hle x2.p2)).trans
    ((negModConst_mod .pow2 hpw c2).mul (wordVal_truncPow2_mod env hle _ hx2.1))
  have h1 := (((hq.add hcm0).add hcm1).add hcm2).sub_right (-cBias)
  convert h1 using 1 <;> ring

/-- Assert `quad - qConst * k - c1 * x1 - c2 * x2 + cBias ≡ 0 (mod rnsLcmTrunc pw)` across all 27 moduli,
    truncating the `2^pow2W` modulus down to `2^pw` for zero extra gates. -/
def rnsAssertQuadLinNeg2CZeroP2 {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2RowsP2 hle q
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw c1
  let c2Neg := negModConst .pow2 pw c2
  let p2rows := qrows ++ nafPow2Rows qNeg (truncPow2 hle k.p2) ++
    nafPow2Rows c1Neg (truncPow2 hle x1.p2) ++ nafPow2Rows c2Neg (truncPow2 hle x2.p2)
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  assertZeroModRows .pow2 hpw p2rows p2bias
  assertPairQuadLinNeg2CZero pairWs_pos q.toPair k.pairs x1.pairs x2.pairs qConst c1 c2 cBias
  assertFermVecQuadLinNeg2CZero fermWs_pos q.toFerm k.ferms x1.ferms x2.ferms qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2Cost (pw : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw c1
  let c2Neg := negModConst .pow2 pw c2
  let nP2 := quadPow2RowCountP2 pw qk + nafPow2RowCount pw qNeg +
    nafPow2RowCount pw c1Neg + nafPow2RowCount pw c2Neg
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  ⟨quadPow2AndsP2 pw qk, quadPow2AndsP2 pw qk⟩ +
  assertZeroModRowsCost .pow2 pw nP2 p2bias +
  assertPairQuadLinNeg2CZeroCost pairWs qk qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroCost fermWs qk qConst c1 c2 cBias

def rnsAssertQuadLinNeg2CZeroP2Elab (pw : ℕ) (qk : RnsQuadKind) (qConst c1 c2 : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pw qConst
  let c1Neg := negModConst .pow2 pw c1
  let c2Neg := negModConst .pow2 pw c2
  let nP2 := quadPow2RowCountP2 pw qk + nafPow2RowCount pw qNeg +
    nafPow2RowCount pw c1Neg + nafPow2RowCount pw c2Neg
  let p2bias := nafPow2Bias pw qNeg + nafPow2Bias pw c1Neg + nafPow2Bias pw c2Neg - cBias
  quadPow2AndsP2 pw qk +
  assertZeroModRowsElab .pow2 pw nP2 p2bias +
  assertPairQuadLinNeg2CZeroElab pairWs qk qConst c1 c2 cBias +
  assertFermVecQuadLinNeg2CZeroElab fermWs qk qConst c1 c2 cBias

theorem rnsAssertQuadLinNeg2CZeroP2_cost {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertQuadLinNeg2CZeroP2 hpw hle q k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2Cost pw q.kind qConst c1 c2 cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2RowsP2_cost hle q) (quadPow2RowsP2_output_len hle q) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pw
       (quadPow2RowCountP2 pw q.kind + nafPow2RowCount pw (negModConst .pow2 pw qConst) +
         nafPow2RowCount pw (negModConst .pow2 pw c1) + nafPow2RowCount pw (negModConst .pow2 pw c2))
       (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw c1) +
         nafPow2Bias pw (negModConst .pow2 pw c2) - cBias))
       (assertZeroModRows_cost .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     CostIs.bind (assertPairQuadLinNeg2CZero_cost pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_cost fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2Cost, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, count_add_assoc, add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2_elab {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertQuadLinNeg2CZeroP2 hpw hle q k x1 x2 qConst c1 c2 cBias)
      (rnsAssertQuadLinNeg2CZeroP2Elab pw q.kind qConst c1 c2 cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2RowsP2_elab hle q) (quadPow2RowsP2_output_len hle q) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pw
       (quadPow2RowCountP2 pw q.kind + nafPow2RowCount pw (negModConst .pow2 pw qConst) +
         nafPow2RowCount pw (negModConst .pow2 pw c1) + nafPow2RowCount pw (negModConst .pow2 pw c2))
       (nafPow2Bias pw (negModConst .pow2 pw qConst) + nafPow2Bias pw (negModConst .pow2 pw c1) +
         nafPow2Bias pw (negModConst .pow2 pw c2) - cBias))
       (assertZeroModRows_elab .pow2 hpw _ _)
       (by simp [hql, nafPow2Rows_len, add_assoc])) fun _ =>
     ElabSpec.bind (assertPairQuadLinNeg2CZero_elab pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias) fun _ =>
     assertFermVecQuadLinNeg2CZero_elab fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias)
    (by simp [rnsAssertQuadLinNeg2CZeroP2Elab, rnsQuad_toPair_kind, rnsQuad_toFerm_kind, add_assoc])

theorem rnsAssertQuadLinNeg2CZeroP2_checked {aff : Prop} {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : aff → RnsQuadAffine q) (hk : aff → RnsAffine k) (hx1 : aff → RnsAffine x1) (hx2 : aff → RnsAffine x2) :
    Checked aff (rnsAssertQuadLinNeg2CZeroP2 hpw hle q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2RowsP2_checked hle q hq) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 hpw _ _ fun h x hx => ?_) fun _ _ => ?_
  · simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact hqr h x hx
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hk h).1) x hx
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hx1 h).1) x hx
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hx2 h).1) x hx
  · refine Checked.bind (assertPairQuadLinNeg2CZero_checked pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.1, (hq h).2.2.1⟩ | sqr a => exact (hq h).2.1)
      (fun h => (hk h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx2 h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinNeg2CZero_checked fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias
      (fun h => by cases q with | empty => trivial | mul a b => exact ⟨(hq h).1.2.2, (hq h).2.2.2⟩ | sqr a => exact (hq h).2.2)
      (fun h => (hk h).2.2) (fun h => (hx1 h).2.2) (fun h => (hx2 h).2.2)

theorem rnsAssertQuadLinNeg2CZeroP2_safe {n pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias : ℤ)
    (hq : RnsQuadReads n q) (hk : RnsReads n k) (hx1 : RnsReads n x1) (hx2 : RnsReads n x2) :
    Safe n (rnsAssertQuadLinNeg2CZeroP2 hpw hle q k x1 x2 qConst c1 c2 cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2RowsP2_safe hle q hq) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 hpw _ _ fun x hx => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx)
    · exact hqr x hx
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hk.1 i hi).mono hm1) x hx
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hx1.1 i hi).mono hm1) x hx
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hx2.1 i hi).mono hm1) x hx
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairQuadLinNeg2CZero_safe pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨pairReads_mono hm12 hq.1.2.1, pairReads_mono hm12 hq.2.2.1⟩ | sqr a => exact pairReads_mono hm12 hq.2.1)
      (pairReads_mono hm12 hk.2.1) (pairReads_mono hm12 hx1.2.1) (pairReads_mono hm12 hx2.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinNeg2CZero_safe fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias
      (by cases q with | empty => trivial | mul a b => exact ⟨fermReads_mono hm123 hq.1.2.2, fermReads_mono hm123 hq.2.2.2⟩ | sqr a => exact fermReads_mono hm123 hq.2.2)
      (fermReads_mono hm123 hk.2.2) (fermReads_mono hm123 hx1.2.2) (fermReads_mono hm123 hx2.2.2)

theorem rnsAssertQuadLinNeg2CZeroP2_sound (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : RnsQuadRepresents env q vq)
    (hk : RnsRepresents env k vk) (hx1 : RnsRepresents env x1 vx1) (hx2 : RnsRepresents env x2 vx2)
    (hzero : (∀ m ∈ rnsModListTrunc pw, (m : ℤ) ∣ (vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias)) →
      vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    soundJudge env (rnsAssertQuadLinNeg2CZeroP2 hpw hle q k x1 x2 qConst c1 c2 cBias)
      (fun _ => vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) := by
  have hqP2 : soundJudge env (quadPow2RowsP2 hle q)
      (fun qrows => listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)]) := by
    cases q with
    | empty => subst hq; exact soundJudge.pure [] (by simp [listWordSum])
    | mul a b =>
        rcases hq with ⟨va, vb, ha, hb, rfl⟩
        exact soundJudge.weaken (xorMulPow2Rows_sound env _ _) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle b.p2 hb.1))
    | sqr a =>
        rcases hq with ⟨va, ha, rfl⟩
        exact soundJudge.weaken (xorSqrPow2Rows_sound env (truncPow2 hle a.p2)) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod env hle a.p2 ha.1).mul (wordVal_truncPow2_mod env hle a.p2 ha.1))
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env hpw _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairQuadLinNeg2CZero_sound env pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    hk.2.1 hx1.2.1 hx2.2.1) fun _ hpair => ?_
  refine soundJudge.weaken (assertFermVecQuadLinNeg2CZero_sound env fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    hk.2.2 hx1.2.2 hx2.2.2) fun _ hferm => ?_
  apply hzero
  intro m hmem
  simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_quad_lin_neg2c_congr_trunc env hpw hle hqr hk hx1 hx2).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · exact hferm m hmem

theorem rnsAssertQuadLinNeg2CZeroP2_complete (env : ProverEnvironment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (q : RnsQuad) (k x1 x2 : RnsVal) (qConst c1 c2 : ℕ) (cBias vq vk vx1 vx2 : ℤ)
    (hq : RnsQuadRepresents env.toEnvironment q vq)
    (hk : RnsRepresents env.toEnvironment k vk)
    (hx1 : RnsRepresents env.toEnvironment x1 vx1)
    (hx2 : RnsRepresents env.toEnvironment x2 vx2)
    (hzero : vq - (qConst : ℤ) * vk - (c1 : ℤ) * vx1 - (c2 : ℤ) * vx2 + cBias = 0) :
    completeJudge env (rnsAssertQuadLinNeg2CZeroP2 hpw hle q k x1 x2 qConst c1 c2 cBias) (fun _ => True) := by
  let E := env.toEnvironment
  have hqP2 : completeJudge env (quadPow2RowsP2 hle q)
      (fun qrows => listWordSum E qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)]) := by
    cases q with
    | empty => subst hq; exact completeJudge.pure [] (by simp [listWordSum])
    | mul a b =>
        rcases hq with ⟨va, vb, ha, hb, rfl⟩
        exact completeJudge.weaken (xorMulPow2Rows_complete env _ _) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle b.p2 hb.1))
    | sqr a =>
        rcases hq with ⟨va, ha, rfl⟩
        exact completeJudge.weaken (xorSqrPow2Rows_complete env (truncPow2 hle a.p2)) fun _ ⟨_, h⟩ =>
          h.trans ((wordVal_truncPow2_mod E hle a.p2 ha.1).mul (wordVal_truncPow2_mod E hle a.p2 ha.1))
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env hpw _ _ (by
    have hcon := pow2_quad_lin_neg2c_congr_trunc E hpw hle (qConst := qConst) (c1 := c1) (c2 := c2) (cBias := cBias) hqr hk hx1 hx2
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairQuadLinNeg2CZero_complete env pairWs_pos q.toPair _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.1, hb.2.1, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.1, rfl⟩)
    hk.2.1 hx1.2.1 hx2.2.1 hzero) fun _ _ => ?_
  exact assertFermVecQuadLinNeg2CZero_complete env fermWs_pos q.toFerm _ _ _ qConst c1 c2 cBias vq vk vx1 vx2
    (by cases q with
      | empty => exact hq
      | mul a b => rcases hq with ⟨va, vb, ha, hb, rfl⟩; exact ⟨va, vb, ha.2.2, hb.2.2, rfl⟩
      | sqr a => rcases hq with ⟨va, ha, rfl⟩; exact ⟨va, ha.2.2, rfl⟩)
    hk.2.2 hx1.2.2 hx2.2.2 hzero

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc30_gt_17_5 : 17 * 2 ^ 508 < 5 * rnsLimitTrunc 30 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc1_gt_2_480 : 2 ^ 480 < rnsLimitTrunc 1 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

private theorem q_lt_49_248_Z : (Specs.BabyJubJub.q : ℤ) < 49 * (2 ^ 248 : ℤ) := by
  have : Specs.BabyJubJub.q < 49 * 2 ^ 248 := by decide
  exact_mod_cast this

set_option exponentiation.threshold 600 in
theorem mulModEq_abs_bound_trunc30 {a b c k : ℕ}
    (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) (hc : c < 2 ^ 254) (hk : k < 2 ^ 255) :
    2 * |(a : ℤ) * (b : ℤ) - (c : ℤ) - (Specs.BabyJubJub.q : ℤ) * (k : ℤ)| < (rnsLimitTrunc 30 : ℤ) := by
  set B : ℤ := 2 ^ 508
  set E : ℤ := (a : ℤ) * (b : ℤ) - (c : ℤ) - (Specs.BabyJubJub.q : ℤ) * (k : ℤ)
  have haZ : (a : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hb
  have hab : (a : ℤ) * (b : ℤ) < B := by
    dsimp [B]
    calc (a : ℤ) * (b : ℤ)
        ≤ (a : ℤ) * (2 ^ 254 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hbZ) (Nat.cast_nonneg a)
      _ < (2 ^ 254 : ℤ) * (2 ^ 254 : ℤ) := mul_lt_mul_of_pos_right haZ (by positivity)
      _ = (2 ^ 508 : ℤ) := by norm_num
  have hab0 : 0 ≤ (a : ℤ) * (b : ℤ) := by positivity
  have hcZ : (c : ℤ) < (2 ^ 254 : ℤ) := by exact_mod_cast hc
  have hc0 : 0 ≤ (c : ℤ) := by positivity
  have hqZ : (Specs.BabyJubJub.q : ℤ) < 49 * (2 ^ 248 : ℤ) := q_lt_49_248_Z
  have hkZ : (k : ℤ) < (2 ^ 255 : ℤ) := by exact_mod_cast hk
  have hqk : (Specs.BabyJubJub.q : ℤ) * (k : ℤ) < 49 * (2 ^ 503 : ℤ) := by
    calc (Specs.BabyJubJub.q : ℤ) * (k : ℤ)
        ≤ (Specs.BabyJubJub.q : ℤ) * (2 ^ 255 : ℤ) := mul_le_mul_of_nonneg_left (le_of_lt hkZ) (by positivity)
      _ < (49 * (2 ^ 248 : ℤ)) * (2 ^ 255 : ℤ) := mul_lt_mul_of_pos_right hqZ (by positivity)
      _ = 49 * (2 ^ 503 : ℤ) := by norm_num
  have hqk0 : 0 ≤ (Specs.BabyJubJub.q : ℤ) * (k : ℤ) := by positivity
  have hupper : 10 * E < 17 * B := by
    have h1 : 10 * ((a : ℤ) * (b : ℤ)) < 10 * B := by linarith
    have h2 : 0 ≤ 10 * (c : ℤ) := by positivity
    have h3 : 0 ≤ 10 * ((Specs.BabyJubJub.q : ℤ) * (k : ℤ)) := by positivity
    dsimp [E]; linarith
  have hlower : 10 * (-E) < 17 * B := by
    have hle : -E ≤ (c : ℤ) + (Specs.BabyJubJub.q : ℤ) * (k : ℤ) := by dsimp [E]; linarith [hab0]
    have hnum : (10 : ℤ) * ((2 ^ 254 : ℤ) + 49 * (2 ^ 503 : ℤ)) < 17 * B := by
      dsimp [B]; norm_num
    have hsum : 10 * ((c : ℤ) + (Specs.BabyJubJub.q : ℤ) * (k : ℤ)) <
        10 * ((2 ^ 254 : ℤ) + 49 * (2 ^ 503 : ℤ)) := by linarith
    linarith
  have h10 : 10 * |E| < 17 * B := by
    rcases le_total 0 E with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; linarith
  have hB : B = (2 ^ 508 : ℤ) := rfl
  have hscaled : 5 * (2 * |E|) < 17 * (2 ^ 508 : ℤ) := by linarith
  have hL : (17 * (2 ^ 508 : ℤ)) < 5 * (rnsLimitTrunc 30 : ℤ) := by
    exact_mod_cast rnsLimitTrunc30_gt_17_5
  linarith

/-! ## Specialized truncated `lam^2 - (2 * x1 + x3) - qConst * k + cBias ≡ 0` -/

def rnsAssertSqrDblX3ZeroP2 {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ) : Circuit K Unit := do
  let qrows ← quadPow2RowsP2 hle (.sqr lam)
  let qNeg := negModConst .pow2 pw qConst
  let p2rows := qrows ++ [shlTruncWord 1 (truncPow2 hle x1.p2), truncPow2 hle x3.p2].map notWord ++
    nafPow2Rows qNeg (truncPow2 hle k.p2)
  assertZeroModRows .pow2 hpw p2rows (nafPow2Bias pw qNeg - 2 - cBias)
  assertPairSqrDblX3Zero pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias
  assertFermVecQuadLinZero fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias

def rnsAssertSqrDblX3ZeroP2Cost (pw : ℕ) (qConst : ℕ) (cBias : ℤ) : Count :=
  let qNeg := negModConst .pow2 pw qConst
  let nP2 := quadPow2RowCountP2 pw .sqr + 2 + nafPow2RowCount pw qNeg
  ⟨quadPow2AndsP2 pw .sqr, quadPow2AndsP2 pw .sqr⟩ +
  assertZeroModRowsCost .pow2 pw nP2 (nafPow2Bias pw qNeg - 2 - cBias) +
  assertPairSqrDblX3ZeroCost pairWs qConst cBias +
  assertFermVecQuadLinZeroCost fermWs .sqr 0 3 qConst cBias

def rnsAssertSqrDblX3ZeroP2Elab (pw : ℕ) (qConst : ℕ) (cBias : ℤ) : ℕ :=
  let qNeg := negModConst .pow2 pw qConst
  let nP2 := quadPow2RowCountP2 pw .sqr + 2 + nafPow2RowCount pw qNeg
  quadPow2AndsP2 pw .sqr +
  assertZeroModRowsElab .pow2 pw nP2 (nafPow2Bias pw qNeg - 2 - cBias) +
  assertPairSqrDblX3ZeroElab pairWs qConst cBias +
  assertFermVecQuadLinZeroElab fermWs .sqr 0 3 qConst cBias

theorem rnsAssertSqrDblX3ZeroP2_cost {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    CostIs (rnsAssertSqrDblX3ZeroP2 hpw hle lam x1 x3 k qConst cBias)
      (rnsAssertSqrDblX3ZeroP2Cost pw qConst cBias) :=
  costIs_eq
    (costIs_bind_pred (quadPow2RowsP2_cost hle (.sqr lam)) (quadPow2RowsP2_output_len hle (.sqr lam)) fun qrows hql =>
     CostIs.bind (costIs_eq (c₂ := assertZeroModRowsCost .pow2 pw
         (quadPow2RowCountP2 pw .sqr + 2 + nafPow2RowCount pw (negModConst .pow2 pw qConst))
         (nafPow2Bias pw (negModConst .pow2 pw qConst) - 2 - cBias))
       (assertZeroModRows_cost .pow2 hpw _ _)
       (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hql, nafPow2Rows_len, RnsQuad.kind])) fun _ =>
     CostIs.bind (assertPairSqrDblX3Zero_cost pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias) fun _ =>
     assertFermVecQuadLinZero_cost fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias)
    (by simp [rnsAssertSqrDblX3ZeroP2Cost, RnsQuad.kind, FermQuad.kind, count_add_assoc, add_assoc])

theorem rnsAssertSqrDblX3ZeroP2_elab {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ) :
    ElabSpec (rnsAssertSqrDblX3ZeroP2 hpw hle lam x1 x3 k qConst cBias)
      (rnsAssertSqrDblX3ZeroP2Elab pw qConst cBias) :=
  ElabSpec.eq
    (elabSpec_bind_pred (quadPow2RowsP2_elab hle (.sqr lam)) (quadPow2RowsP2_output_len hle (.sqr lam)) fun qrows hql =>
     ElabSpec.bind (ElabSpec.eq (l₂ := assertZeroModRowsElab .pow2 pw
         (quadPow2RowCountP2 pw .sqr + 2 + nafPow2RowCount pw (negModConst .pow2 pw qConst))
         (nafPow2Bias pw (negModConst .pow2 pw qConst) - 2 - cBias))
       (assertZeroModRows_elab .pow2 hpw _ _)
       (by simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hql, nafPow2Rows_len, RnsQuad.kind])) fun _ =>
     ElabSpec.bind (assertPairSqrDblX3Zero_elab pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias) fun _ =>
     assertFermVecQuadLinZero_elab fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias)
    (by simp [rnsAssertSqrDblX3ZeroP2Elab, RnsQuad.kind, FermQuad.kind, add_assoc])

theorem rnsAssertSqrDblX3ZeroP2_checked {aff : Prop} {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (hlam : aff → RnsAffine lam) (hx1 : aff → RnsAffine x1)
    (hx3 : aff → RnsAffine x3) (hk : aff → RnsAffine k) :
    Checked aff (rnsAssertSqrDblX3ZeroP2 hpw hle lam x1 x3 k qConst cBias) (fun _ => True) := by
  refine Checked.bind (quadPow2RowsP2_checked hle (.sqr lam) (fun h => hlam h)) fun qrows hqr => ?_
  refine Checked.bind (assertZeroModRows_checked .pow2 hpw _ _ fun h z hz => ?_) fun _ _ => ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | ⟨y, hy, rfl⟩) | hz)
    · exact hqr h z hz
    · rcases hy with rfl | rfl
      · exact affine_notWord (affine_shlTruncWord 1 (affine_truncPow2 hle (hx1 h).1))
      · exact affine_notWord (affine_truncPow2 hle (hx3 h).1)
    · exact affine_nafPow2Rows _ (affine_truncPow2 hle (hk h).1) z hz
  · refine Checked.bind (assertPairSqrDblX3Zero_checked pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias
      (fun h => (hlam h).2.1) (fun h => (hx1 h).2.1) (fun h => (hx3 h).2.1) (fun h => (hk h).2.1)) fun _ _ => ?_
    exact assertFermVecQuadLinZero_checked fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias
      (fun h => (hlam h).2.2) (fun _ _ hx => by cases hx)
      (fun h z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> first | exact (hx1 h).2.2 | exact (hx3 h).2.2)
      (fun h => (hk h).2.2)

theorem rnsAssertSqrDblX3ZeroP2_safe {n pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias : ℤ)
    (hlam : RnsReads n lam) (hx1 : RnsReads n x1)
    (hx3 : RnsReads n x3) (hk : RnsReads n k) :
    Safe n (rnsAssertSqrDblX3ZeroP2 hpw hle lam x1 x3 k qConst cBias) (fun _ _ => True) := by
  refine Safe.bind (quadPow2RowsP2_safe hle (.sqr lam) hlam) fun _ hm1 qrows hqr => ?_
  refine Safe.bind (assertZeroModRows_safe .pow2 hpw _ _ fun z hz => ?_) fun _ hm2 _ _ => ?_
  · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with ((hz | ⟨y, hy, rfl⟩) | hz)
    · exact hqr z hz
    · rcases hy with rfl | rfl
      · exact reads_notWord (reads_shlTruncWord 1 (fun i hi => (reads_truncPow2 hle hx1.1 i hi).mono hm1))
      · exact reads_notWord (fun i hi => (reads_truncPow2 hle hx3.1 i hi).mono hm1)
    · exact reads_nafPow2Rows _ (fun i hi => (reads_truncPow2 hle hk.1 i hi).mono hm1) z hz
  · have hm12 := le_trans hm1 hm2
    refine Safe.bind (assertPairSqrDblX3Zero_safe pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs qConst cBias
      (pairReads_mono hm12 hlam.2.1) (pairReads_mono hm12 hx1.2.1)
      (pairReads_mono hm12 hx3.2.1) (pairReads_mono hm12 hk.2.1)) fun _ hm3 _ _ => ?_
    have hm123 := le_trans hm12 hm3
    exact assertFermVecQuadLinZero_safe fermWs_pos (.sqr lam.ferms) [] [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias
      (fermReads_mono hm123 hlam.2.2) (fun _ hx => by cases hx)
      (fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;>
          first | exact fermReads_mono hm123 hx1.2.2 | exact fermReads_mono hm123 hx3.2.2)
      (fermReads_mono hm123 hk.2.2)

private theorem pow2_sqr_dbl_x3_congr_trunc (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    {qrows : List (Word pw)} {x1 x3 k : RnsVal}
    {qConst : ℕ} {cBias vq vx1 vx3 vk : ℤ}
    (hq : listWordSum env qrows ≡ vq [ZMOD (modVal .pow2 pw : ℤ)])
    (hx1 : RnsRepresents env x1 vx1) (hx3 : RnsRepresents env x3 vx3) (hk : RnsRepresents env k vk) :
    listWordSum env (qrows ++ [shlTruncWord 1 (truncPow2 hle x1.p2), truncPow2 hle x3.p2].map notWord ++
        nafPow2Rows (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)) -
        (nafPow2Bias pw (negModConst .pow2 pw qConst) - 2 - cBias) ≡
      vq - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias [ZMOD (modVal .pow2 pw : ℤ)] := by
  rw [listWordSum_append, listWordSum_append]
  have htr1 : (wordVal env (truncPow2 hle x1.p2) : ℤ) ≡ vx1 [ZMOD (2 ^ pw : ℤ)] :=
    wordVal_truncPow2_mod env hle x1.p2 hx1.1
  have hshl : (wordVal env (shlTruncWord 1 (truncPow2 hle x1.p2)) : ℤ) ≡ 2 * vx1 [ZMOD (2 ^ pw : ℤ)] := by
    have h1 := wordVal_shlTruncWord_mod env 1 hpw (truncPow2 hle x1.p2)
    simpa [pow_one] using h1.trans (htr1.mul_left 2)
  have hx3t : (wordVal env (truncPow2 hle x3.p2) : ℤ) ≡ vx3 [ZMOD (2 ^ pw : ℤ)] :=
    wordVal_truncPow2_mod env hle x3.p2 hx3.1
  have hneg := listWordSum_map_notWord_pow2 env
    [shlTruncWord 1 (truncPow2 hle x1.p2), truncPow2 hle x3.p2] [2 * vx1, vx3]
    (.cons hshl (.cons hx3t .nil))
  have hlen : ([shlTruncWord 1 (truncPow2 hle x1.p2), truncPow2 hle x3.p2] : List (Word pw)).length = 2 := rfl
  have hsum : ([2 * vx1, vx3] : List ℤ).sum = 2 * vx1 + vx3 := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
  rw [hlen, hsum] at hneg
  have hcm := (listWordSum_nafPow2Rows env (negModConst .pow2 pw qConst) (truncPow2 hle k.p2)).trans
    ((negModConst_mod .pow2 hpw qConst).mul (wordVal_truncPow2_mod env hle k.p2 hk.1))
  have h1 := ((hq.add hneg).add hcm).sub_right (-2 - cBias)
  convert h1 using 1 <;> ring

theorem rnsAssertSqrDblX3ZeroP2_sound (env : Environment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias vlam vx1 vx3 vk : ℤ)
    (hlam : RnsRepresents env lam vlam) (hx1 : RnsRepresents env x1 vx1)
    (hx3 : RnsRepresents env x3 vx3) (hk : RnsRepresents env k vk)
    (habs : 2 * |vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias| < (rnsLimitTrunc pw : ℤ)) :
    soundJudge env (rnsAssertSqrDblX3ZeroP2 hpw hle lam x1 x3 k qConst cBias)
      (fun _ => vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias = 0) := by
  have hqP2 : soundJudge env (quadPow2RowsP2 hle (.sqr lam))
      (fun qrows => listWordSum env qrows ≡ vlam * vlam [ZMOD (modVal .pow2 pw : ℤ)]) :=
    soundJudge.weaken (xorSqrPow2Rows_sound env (truncPow2 hle lam.p2)) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env hle lam.p2 hlam.1).mul (wordVal_truncPow2_mod env hle lam.p2 hlam.1))
  refine soundJudge.bind hqP2 fun qrows hqr => ?_
  refine soundJudge.bind (assertZeroModRows_sound .pow2 env hpw _ _) fun _ hp2 => ?_
  refine soundJudge.bind (assertPairSqrDblX3Zero_sound env pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs
    qConst cBias vlam vx1 vx3 vk hlam.2.1 hx1.2.1 hx3.2.1 hk.2.1) fun _ hpair => ?_
  have hnf : List.Forall₂ (FermRepresents env) [x1.ferms, x1.ferms, x3.ferms] [vx1, vx1, vx3] :=
    .cons hx1.2.2 (.cons hx1.2.2 (.cons hx3.2.2 .nil))
  refine soundJudge.weaken (assertFermVecQuadLinZero_sound env fermWs_pos (.sqr lam.ferms) []
    [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias (vlam * vlam) vk [] [vx1, vx1, vx3]
    ⟨vlam, hlam.2.2, rfl⟩ .nil hnf hk.2.2) fun _ hferm => ?_
  apply rnsCRT_unique_trunc pw _ habs
  intro m hmem
  simp only [rnsModListTrunc, List.mem_cons, List.mem_append] at hmem
  rcases hmem with rfl | (hmem | hmem)
  · have h0 := Int.modEq_zero_iff_dvd.mpr hp2
    have hd := Int.modEq_zero_iff_dvd.mp ((pow2_sqr_dbl_x3_congr_trunc env hpw hle hqr hx1 hx3 hk).symm.trans h0)
    simpa [modVal] using hd
  · exact hpair m hmem
  · convert hferm m hmem using 1
    simp only [List.sum_nil, List.sum_cons, add_zero]; ring

theorem rnsAssertSqrDblX3ZeroP2_complete (env : ProverEnvironment K) {pw : ℕ} (hpw : 1 ≤ pw) (hle : pw ≤ pow2W)
    (lam x1 x3 k : RnsVal) (qConst : ℕ) (cBias vlam vx1 vx3 vk : ℤ)
    (hlam : RnsRepresents env.toEnvironment lam vlam) (hx1 : RnsRepresents env.toEnvironment x1 vx1)
    (hx3 : RnsRepresents env.toEnvironment x3 vx3) (hk : RnsRepresents env.toEnvironment k vk)
    (hzero : vlam * vlam - (2 * vx1 + vx3) - (qConst : ℤ) * vk + cBias = 0) :
    completeJudge env (rnsAssertSqrDblX3ZeroP2 hpw hle lam x1 x3 k qConst cBias) (fun _ => True) := by
  have hqP2 : completeJudge env (quadPow2RowsP2 hle (.sqr lam))
      (fun qrows => listWordSum env.toEnvironment qrows ≡ vlam * vlam [ZMOD (modVal .pow2 pw : ℤ)]) :=
    completeJudge.weaken (xorSqrPow2Rows_complete env (truncPow2 hle lam.p2)) fun _ ⟨_, h⟩ =>
      h.trans ((wordVal_truncPow2_mod env.toEnvironment hle lam.p2 hlam.1).mul
        (wordVal_truncPow2_mod env.toEnvironment hle lam.p2 hlam.1))
  refine completeJudge.bind hqP2 fun qrows hqr => ?_
  refine completeJudge.bind (assertZeroModRows_complete .pow2 env hpw _ _ (by
    have hcon := pow2_sqr_dbl_x3_congr_trunc env.toEnvironment hpw hle (qConst := qConst) (cBias := cBias) hqr hx1 hx3 hk
    rw [hzero] at hcon
    exact Int.modEq_zero_iff_dvd.mp hcon)) fun _ _ => ?_
  refine completeJudge.bind (assertPairSqrDblX3Zero_complete env pairWs_ge2 lam.pairs x1.pairs x3.pairs k.pairs
    qConst cBias vlam vx1 vx3 vk hlam.2.1 hx1.2.1 hx3.2.1 hk.2.1 hzero) fun _ _ => ?_
  have hnf : List.Forall₂ (FermRepresents env.toEnvironment) [x1.ferms, x1.ferms, x3.ferms] [vx1, vx1, vx3] :=
    .cons hx1.2.2 (.cons hx1.2.2 (.cons hx3.2.2 .nil))
  exact assertFermVecQuadLinZero_complete env fermWs_pos (.sqr lam.ferms) []
    [x1.ferms, x1.ferms, x3.ferms] k.ferms qConst cBias (vlam * vlam) vk [] [vx1, vx1, vx3]
    ⟨vlam, hlam.2.2, rfl⟩ .nil hnf hk.2.2 (by simp only [List.sum_nil, List.sum_cons, add_zero]; linarith)

set_option exponentiation.threshold 600 in
theorem rnsLimitTrunc32_gt_add : 1065 * 2 ^ 508 < 100 * rnsLimitTrunc 32 := by
  simp only [rnsLimitTrunc, rnsLcmTrunc, rnsModListTrunc, pairModList, fermModList, listLcm,
    List.cons_append, List.nil_append]
  norm_num

end Solution.BabyJubJubScalarMulGF2.GF2RnsVec


