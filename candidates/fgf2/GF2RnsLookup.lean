import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

/-!
# Zero-Constraint 1-Hot RNS Table Selection & RNS Mux (`GF2RnsLookup`)

Provides:
- `selectConstTableRns oh f`: selects `(f idx) mod m_i` for every modulus `m_i` in the
  27-modulus RNS basis directly from a 1-hot vector `oh` at **0 allocations, 0 constraints**.
- `muxRns s a b`: 563-bit multiplexer over `RnsVal` (`563` allocations, `563` constraints).
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec

/-! ## 1. Zero-Constraint `selectConstTableRns` -/

def selectConstTablePairVec {n : ℕ} (oh : Word n) :
    (ws : List ℕ) → (Fin n → ℕ) → PairVec ws
  | [], _ => .nil
  | w :: ws, f =>
    .cons
      (selectConstTable w oh (fun j => f j % modVal .mers w))
      (selectConstTable (w + 1) oh (fun j => f j % modVal .ferm w))
      (selectConstTablePairVec oh ws f)

def selectConstTableFermVec {n : ℕ} (oh : Word n) :
    (ws : List ℕ) → (Fin n → ℕ) → FermVec ws
  | [], _ => .nil
  | w :: ws, f =>
    .cons
      (selectConstTable (w + 1) oh (fun j => f j % modVal .ferm w))
      (selectConstTableFermVec oh ws f)

def selectConstTableRns {n : ℕ} (oh : Word n) (f : Fin n → ℕ) : RnsVal where
  p2 := selectConstTable pow2W oh (fun j => f j % modVal .pow2 pow2W)
  pairs := selectConstTablePairVec oh pairWs f
  ferms := selectConstTableFermVec oh fermWs f

theorem affine_selectConstTablePairVec {n : ℕ} {oh : Word n} (hoh : GF2Core.AffineW oh) :
    ∀ (ws : List ℕ) (f : Fin n → ℕ), PairAffine (selectConstTablePairVec oh ws f)
  | [], _ => trivial
  | w :: ws, f =>
    ⟨affine_selectConstTable w hoh _,
     affine_selectConstTable (w + 1) hoh _,
     affine_selectConstTablePairVec hoh ws f⟩

theorem affine_selectConstTableFermVec {n : ℕ} {oh : Word n} (hoh : GF2Core.AffineW oh) :
    ∀ (ws : List ℕ) (f : Fin n → ℕ), FermAffine (selectConstTableFermVec oh ws f)
  | [], _ => trivial
  | w :: ws, f =>
    ⟨affine_selectConstTable (w + 1) hoh _,
     affine_selectConstTableFermVec hoh ws f⟩

theorem affine_selectConstTableRns {n : ℕ} {oh : Word n} (hoh : GF2Core.AffineW oh)
    (f : Fin n → ℕ) : RnsAffine (selectConstTableRns oh f) :=
  ⟨affine_selectConstTable pow2W hoh _,
   affine_selectConstTablePairVec hoh pairWs f,
   affine_selectConstTableFermVec hoh fermWs f⟩

theorem reads_selectConstTablePairVec {k n : ℕ} {oh : Word n} (hoh : ReadsW k oh) :
    ∀ (ws : List ℕ) (f : Fin n → ℕ), PairReads k (selectConstTablePairVec oh ws f)
  | [], _ => trivial
  | w :: ws, f =>
    ⟨reads_selectConstTable w hoh _,
     reads_selectConstTable (w + 1) hoh _,
     reads_selectConstTablePairVec hoh ws f⟩

theorem reads_selectConstTableFermVec {k n : ℕ} {oh : Word n} (hoh : ReadsW k oh) :
    ∀ (ws : List ℕ) (f : Fin n → ℕ), FermReads k (selectConstTableFermVec oh ws f)
  | [], _ => trivial
  | w :: ws, f =>
    ⟨reads_selectConstTable (w + 1) hoh _,
     reads_selectConstTableFermVec hoh ws f⟩

theorem reads_selectConstTableRns {k n : ℕ} {oh : Word n} (hoh : ReadsW k oh)
    (f : Fin n → ℕ) : RnsReads k (selectConstTableRns oh f) :=
  ⟨reads_selectConstTable pow2W hoh _,
   reads_selectConstTablePairVec hoh pairWs f,
   reads_selectConstTableFermVec hoh fermWs f⟩

private theorem mod_lt_pow2_pow2 (a w : ℕ) : a % modVal .pow2 w < 2 ^ w := by
  rw [modVal]; exact Nat.mod_lt a (Nat.two_pow_pos w)

private theorem mod_lt_pow2_mers (a w : ℕ) (hw : 1 ≤ w) : a % modVal .mers w < 2 ^ w := by
  rw [modVal]
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (by decide) hw
    omega
  exact lt_of_lt_of_le (Nat.mod_lt a hpos) (Nat.sub_le _ _)

private theorem mod_lt_pow2_ferm (a w : ℕ) : a % modVal .ferm w < 2 ^ (w + 1) := by
  rw [modVal]
  have hpos : 0 < 2 ^ w + 1 := by positivity
  have hle : 2 ^ w + 1 ≤ 2 ^ (w + 1) := by
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [pow_succ, mul_two]; omega
  exact lt_of_lt_of_le (Nat.mod_lt a hpos) hle

private theorem natCast_mod_modEq_int (a m : ℕ) :
    ((a % m : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨((a / m : ℕ) : ℤ), ?_⟩
  have h : (m : ℤ) * ((a / m : ℕ) : ℤ) + ((a % m : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a m
  linarith

theorem pairRepresents_selectConstTablePairVec (env : Environment K) {n : ℕ}
    (oh : Word n) (idx : ℕ) (hidx : idx < n)
    (hoh : ∀ i (hi : i < n), oh[i].eval env = if i = idx then 1 else 0) :
    ∀ (ws : List ℕ), AllPos ws → ∀ (f : Fin n → ℕ),
      PairRepresents env (selectConstTablePairVec oh ws f) (f ⟨idx, hidx⟩ : ℤ)
  | [], _, _ => trivial
  | w :: ws, hws, f => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ⟨?_, ?_, pairRepresents_selectConstTablePairVec env oh idx hidx hoh ws
      (fun u hu => hws u (List.mem_cons_of_mem w hu)) f⟩
    · rw [wordVal_selectConstTable env w oh _ idx hidx hoh,
          Nat.mod_eq_of_lt (mod_lt_pow2_mers _ w hw)]
      exact natCast_mod_modEq_int (f ⟨idx, hidx⟩) (modVal .mers w)
    · rw [wordVal_selectConstTable env (w + 1) oh _ idx hidx hoh,
          Nat.mod_eq_of_lt (mod_lt_pow2_ferm _ w)]
      exact natCast_mod_modEq_int (f ⟨idx, hidx⟩) (modVal .ferm w)

theorem fermRepresents_selectConstTableFermVec (env : Environment K) {n : ℕ}
    (oh : Word n) (idx : ℕ) (hidx : idx < n)
    (hoh : ∀ i (hi : i < n), oh[i].eval env = if i = idx then 1 else 0) :
    ∀ (ws : List ℕ), AllPos ws → ∀ (f : Fin n → ℕ),
      FermRepresents env (selectConstTableFermVec oh ws f) (f ⟨idx, hidx⟩ : ℤ)
  | [], _, _ => trivial
  | w :: ws, hws, f => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ⟨?_, fermRepresents_selectConstTableFermVec env oh idx hidx hoh ws
      (fun u hu => hws u (List.mem_cons_of_mem w hu)) f⟩
    rw [wordVal_selectConstTable env (w + 1) oh _ idx hidx hoh,
        Nat.mod_eq_of_lt (mod_lt_pow2_ferm _ w)]
    exact natCast_mod_modEq_int (f ⟨idx, hidx⟩) (modVal .ferm w)

theorem rnsRepresents_selectConstTableRns (env : Environment K) {n : ℕ}
    (oh : Word n) (idx : ℕ) (hidx : idx < n)
    (hoh : ∀ i (hi : i < n), oh[i].eval env = if i = idx then 1 else 0)
    (f : Fin n → ℕ) :
    RnsRepresents env (selectConstTableRns oh f) (f ⟨idx, hidx⟩ : ℤ) := by
  refine ⟨?_, pairRepresents_selectConstTablePairVec env oh idx hidx hoh pairWs pairWs_pos f,
    fermRepresents_selectConstTableFermVec env oh idx hidx hoh fermWs fermWs_pos f⟩
  simp only [selectConstTableRns]
  rw [wordVal_selectConstTable env pow2W oh _ idx hidx hoh,
      Nat.mod_eq_of_lt (mod_lt_pow2_pow2 _ pow2W)]
  exact natCast_mod_modEq_int (f ⟨idx, hidx⟩) (modVal .pow2 pow2W)

/-! ## 2. `muxRns`: 563-Bit RNS Multiplexer -/

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl

private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl

private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

def muxPairVec (s : Wire) : {ws : List ℕ} → PairVec ws → PairVec ws → Circuit K (PairVec ws)
  | [], .nil, .nil => pure .nil
  | _ :: _, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂ => do
    let m ← muxWord s m₁ m₂
    let f ← muxWord s f₁ f₂
    let r ← muxPairVec s r₁ r₂
    return .cons m f r

def pairVecBits : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + (w + 1) + pairVecBits ws

theorem muxPairVec_cost (s : Wire) :
    ∀ {ws : List ℕ} (a b : PairVec ws), CostIs (muxPairVec s a b) ⟨pairVecBits ws, pairVecBits ws⟩
  | [], .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂ =>
    costIs_eq
      (CostIs.bind (muxWord_cost s m₁ m₂) fun _ =>
       CostIs.bind (muxWord_cost s f₁ f₂) fun _ =>
       CostIs.bind (muxPairVec_cost s r₁ r₂) fun _ =>
       CostIs.pure _)
      (by simp only [pairVecBits, count_add_zero, count_add_mk, Nat.add_assoc])

theorem muxPairVec_elab (s : Wire) :
    ∀ {ws : List ℕ} (a b : PairVec ws), ElabSpec (muxPairVec s a b) (pairVecBits ws)
  | [], .nil, .nil => ElabSpec.pure _
  | w :: ws, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂ =>
    ElabSpec.eq
      (ElabSpec.bind (muxWord_elab s m₁ m₂) fun _ =>
       ElabSpec.bind (muxWord_elab s f₁ f₂) fun _ =>
       ElabSpec.bind (muxPairVec_elab s r₁ r₂) fun _ =>
       ElabSpec.pure _)
      (by simp only [pairVecBits, Nat.add_zero, Nat.add_assoc])

theorem muxPairVec_checked {aff : Prop} (s : Wire) (hs : aff → Affine s) :
    ∀ {ws : List ℕ} (a b : PairVec ws),
      (aff → PairAffine a) → (aff → PairAffine b) →
      Checked aff (muxPairVec s a b) PairAffine
  | [], .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂, ha, hb =>
    Checked.bind (muxWord_checked s m₁ m₂ hs (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hm =>
    Checked.bind (muxWord_checked s f₁ f₂ hs (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hf =>
    Checked.bind (muxPairVec_checked s hs r₁ r₂ (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hr =>
    Checked.pure _ fun h => ⟨hm h, hf h, hr h⟩

theorem muxPairVec_safe {k : ℕ} (s : Wire) (hs : Reads k s) :
    ∀ {ws : List ℕ} (a b : PairVec ws),
      PairReads k a → PairReads k b →
      Safe k (muxPairVec s a b) (fun k' r => PairReads k' r)
  | [], .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂, ha, hb =>
    Safe.bind (muxWord_safe s m₁ m₂ hs ha.1 hb.1) fun _ hk1 _ hm =>
    Safe.bind (muxWord_safe s f₁ f₂ (hs.mono hk1)
      (fun i hi => (ha.2.1 i hi).mono hk1) (fun i hi => (hb.2.1 i hi).mono hk1)) fun _ hk2 _ hf =>
    have hk12 := le_trans hk1 hk2
    Safe.bind (muxPairVec_safe s (hs.mono hk12) r₁ r₂
      (pairReads_mono hk12 ha.2.2) (pairReads_mono hk12 hb.2.2)) fun _ hk3 _ hr =>
    Safe.pure _ fun _ hk4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hk2 (le_trans hk3 hk4)),
       fun i hi => (hf i hi).mono (le_trans hk3 hk4),
       pairReads_mono hk4 hr⟩

theorem muxPairVec_sound (env : Environment K) (s : Wire) :
    ∀ {ws : List ℕ} (a b : PairVec ws) (va vb : ℤ),
      PairRepresents env a va → PairRepresents env b vb →
      soundJudge env (muxPairVec s a b) (fun r =>
        PairRepresents env r (if s.eval env = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | _ :: _, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂, va, vb, ha, hb =>
    soundJudge.bind (muxWord_sound env s m₁ m₂) fun m hm =>
    soundJudge.bind (muxWord_sound env s f₁ f₂) fun f hf =>
    soundJudge.bind (muxPairVec_sound env s r₁ r₂ va vb ha.2.2 hb.2.2) fun r hr =>
    soundJudge.pure _ ⟨by rw [hm]; split_ifs <;> [exact ha.1; exact hb.1],
      by rw [hf]; split_ifs <;> [exact ha.2.1; exact hb.2.1], hr⟩

theorem muxPairVec_complete (env : ProverEnvironment K) (s : Wire) :
    ∀ {ws : List ℕ} (a b : PairVec ws) (va vb : ℤ),
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      completeJudge env (muxPairVec s a b) (fun r =>
        PairRepresents env.toEnvironment r (if s.eval env.toEnvironment = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | _ :: _, .cons m₁ f₁ r₁, .cons m₂ f₂ r₂, va, vb, ha, hb =>
    completeJudge.bind (muxWord_complete env s m₁ m₂) fun m hm =>
    completeJudge.bind (muxWord_complete env s f₁ f₂) fun f hf =>
    completeJudge.bind (muxPairVec_complete env s r₁ r₂ va vb ha.2.2 hb.2.2) fun r hr =>
    completeJudge.pure _ ⟨by rw [hm]; split_ifs <;> [exact ha.1; exact hb.1],
      by rw [hf]; split_ifs <;> [exact ha.2.1; exact hb.2.1], hr⟩

def muxFermVec (s : Wire) : {ws : List ℕ} → FermVec ws → FermVec ws → Circuit K (FermVec ws)
  | [], .nil, .nil => pure .nil
  | _ :: _, .cons f₁ r₁, .cons f₂ r₂ => do
    let f ← muxWord s f₁ f₂
    let r ← muxFermVec s r₁ r₂
    return .cons f r

def fermVecBits : List ℕ → ℕ
  | [] => 0
  | w :: ws => (w + 1) + fermVecBits ws

theorem muxFermVec_cost (s : Wire) :
    ∀ {ws : List ℕ} (a b : FermVec ws), CostIs (muxFermVec s a b) ⟨fermVecBits ws, fermVecBits ws⟩
  | [], .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, .cons f₁ r₁, .cons f₂ r₂ =>
    costIs_eq
      (CostIs.bind (muxWord_cost s f₁ f₂) fun _ =>
       CostIs.bind (muxFermVec_cost s r₁ r₂) fun _ =>
       CostIs.pure _)
      (by simp only [fermVecBits, count_add_zero, count_add_mk, Nat.add_assoc])

theorem muxFermVec_elab (s : Wire) :
    ∀ {ws : List ℕ} (a b : FermVec ws), ElabSpec (muxFermVec s a b) (fermVecBits ws)
  | [], .nil, .nil => ElabSpec.pure _
  | w :: ws, .cons f₁ r₁, .cons f₂ r₂ =>
    ElabSpec.eq
      (ElabSpec.bind (muxWord_elab s f₁ f₂) fun _ =>
       ElabSpec.bind (muxFermVec_elab s r₁ r₂) fun _ =>
       ElabSpec.pure _)
      (by simp only [fermVecBits, Nat.add_zero, Nat.add_assoc])

theorem muxFermVec_checked {aff : Prop} (s : Wire) (hs : aff → Affine s) :
    ∀ {ws : List ℕ} (a b : FermVec ws),
      (aff → FermAffine a) → (aff → FermAffine b) →
      Checked aff (muxFermVec s a b) FermAffine
  | [], .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, .cons f₁ r₁, .cons f₂ r₂, ha, hb =>
    Checked.bind (muxWord_checked s f₁ f₂ hs (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hf =>
    Checked.bind (muxFermVec_checked s hs r₁ r₂ (fun h => (ha h).2) (fun h => (hb h).2)) fun _ hr =>
    Checked.pure _ fun h => ⟨hf h, hr h⟩

theorem muxFermVec_safe {k : ℕ} (s : Wire) (hs : Reads k s) :
    ∀ {ws : List ℕ} (a b : FermVec ws),
      FermReads k a → FermReads k b →
      Safe k (muxFermVec s a b) (fun k' r => FermReads k' r)
  | [], .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, .cons f₁ r₁, .cons f₂ r₂, ha, hb =>
    Safe.bind (muxWord_safe s f₁ f₂ hs ha.1 hb.1) fun _ hk1 _ hf =>
    Safe.bind (muxFermVec_safe s (hs.mono hk1) r₁ r₂
      (fermReads_mono hk1 ha.2) (fermReads_mono hk1 hb.2)) fun _ hk2 _ hr =>
    Safe.pure _ fun _ hk3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hk2 hk3),
       fermReads_mono hk3 hr⟩

theorem muxFermVec_sound (env : Environment K) (s : Wire) :
    ∀ {ws : List ℕ} (a b : FermVec ws) (va vb : ℤ),
      FermRepresents env a va → FermRepresents env b vb →
      soundJudge env (muxFermVec s a b) (fun r =>
        FermRepresents env r (if s.eval env = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | _ :: _, .cons f₁ r₁, .cons f₂ r₂, va, vb, ha, hb =>
    soundJudge.bind (muxWord_sound env s f₁ f₂) fun f hf =>
    soundJudge.bind (muxFermVec_sound env s r₁ r₂ va vb ha.2 hb.2) fun r hr =>
    soundJudge.pure _ ⟨by rw [hf]; split_ifs <;> [exact ha.1; exact hb.1], hr⟩

theorem muxFermVec_complete (env : ProverEnvironment K) (s : Wire) :
    ∀ {ws : List ℕ} (a b : FermVec ws) (va vb : ℤ),
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      completeJudge env (muxFermVec s a b) (fun r =>
        FermRepresents env.toEnvironment r (if s.eval env.toEnvironment = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | _ :: _, .cons f₁ r₁, .cons f₂ r₂, va, vb, ha, hb =>
    completeJudge.bind (muxWord_complete env s f₁ f₂) fun f hf =>
    completeJudge.bind (muxFermVec_complete env s r₁ r₂ va vb ha.2 hb.2) fun r hr =>
    completeJudge.pure _ ⟨by rw [hf]; split_ifs <;> [exact ha.1; exact hb.1], hr⟩

def muxRns (s : Wire) (a b : RnsVal) : Circuit K RnsVal := do
  let p2 ← muxWord s a.p2 b.p2
  let pairs ← muxPairVec s a.pairs b.pairs
  let ferms ← muxFermVec s a.ferms b.ferms
  return ⟨p2, pairs, ferms⟩

def muxRnsBits : ℕ := pow2W + pairVecBits pairWs + fermVecBits fermWs
def muxRnsCost : Count := ⟨muxRnsBits, muxRnsBits⟩
def muxRnsElab : ℕ := muxRnsBits

theorem muxRns_cost (s : Wire) (a b : RnsVal) : CostIs (muxRns s a b) muxRnsCost :=
  costIs_eq
    (CostIs.bind (muxWord_cost s a.p2 b.p2) fun _ =>
     CostIs.bind (muxPairVec_cost s a.pairs b.pairs) fun _ =>
     CostIs.bind (muxFermVec_cost s a.ferms b.ferms) fun _ =>
     CostIs.pure _)
    (by simp only [muxRnsCost, muxRnsBits, count_add_zero, count_add_mk, Nat.add_assoc])

theorem muxRns_elab (s : Wire) (a b : RnsVal) : ElabSpec (muxRns s a b) muxRnsElab :=
  ElabSpec.eq
    (ElabSpec.bind (muxWord_elab s a.p2 b.p2) fun _ =>
     ElabSpec.bind (muxPairVec_elab s a.pairs b.pairs) fun _ =>
     ElabSpec.bind (muxFermVec_elab s a.ferms b.ferms) fun _ =>
     ElabSpec.pure _)
    (by simp only [muxRnsElab, muxRnsBits, Nat.add_zero, Nat.add_assoc])

theorem muxRns_checked {aff : Prop} (s : Wire) (a b : RnsVal)
    (hs : aff → Affine s) (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) :
    Checked aff (muxRns s a b) RnsAffine :=
  Checked.bind (muxWord_checked s a.p2 b.p2 hs (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hp2 =>
  Checked.bind (muxPairVec_checked s hs a.pairs b.pairs (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hp =>
  Checked.bind (muxFermVec_checked s hs a.ferms b.ferms (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hf =>
  Checked.pure _ fun h => ⟨hp2 h, hp h, hf h⟩

theorem muxRns_safe {k : ℕ} (s : Wire) (a b : RnsVal)
    (hs : Reads k s) (ha : RnsReads k a) (hb : RnsReads k b) :
    Safe k (muxRns s a b) (fun k' r => RnsReads k' r) :=
  Safe.bind (muxWord_safe s a.p2 b.p2 hs ha.1 hb.1) fun _ hk1 _ hp2 =>
  Safe.bind (muxPairVec_safe s (hs.mono hk1) a.pairs b.pairs
    (pairReads_mono hk1 ha.2.1) (pairReads_mono hk1 hb.2.1)) fun _ hk2 _ hp =>
  have hk12 := le_trans hk1 hk2
  Safe.bind (muxFermVec_safe s (hs.mono hk12) a.ferms b.ferms
    (fermReads_mono hk12 ha.2.2) (fermReads_mono hk12 hb.2.2)) fun _ hk3 _ hf =>
  Safe.pure _ fun _ hk4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hk2 (le_trans hk3 hk4)),
     pairReads_mono (le_trans hk3 hk4) hp,
     fermReads_mono hk4 hf⟩

theorem muxRns_sound (env : Environment K) (s : Wire) (a b : RnsVal) (va vb : ℤ)
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) :
    soundJudge env (muxRns s a b) (fun r =>
      RnsRepresents env r (if s.eval env = 1 then va else vb)) :=
  soundJudge.bind (muxWord_sound env s a.p2 b.p2) fun _ hp2 =>
  soundJudge.bind (muxPairVec_sound env s a.pairs b.pairs va vb ha.2.1 hb.2.1) fun _ hp =>
  soundJudge.bind (muxFermVec_sound env s a.ferms b.ferms va vb ha.2.2 hb.2.2) fun _ hf =>
  soundJudge.pure _ ⟨by rw [hp2]; split_ifs <;> [exact ha.1; exact hb.1], hp, hf⟩

theorem muxRns_complete (env : ProverEnvironment K) (s : Wire) (a b : RnsVal) (va vb : ℤ)
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (muxRns s a b) (fun r =>
      RnsRepresents env.toEnvironment r (if s.eval env.toEnvironment = 1 then va else vb)) :=
  completeJudge.bind (muxWord_complete env s a.p2 b.p2) fun _ hp2 =>
  completeJudge.bind (muxPairVec_complete env s a.pairs b.pairs va vb ha.2.1 hb.2.1) fun _ hp =>
  completeJudge.bind (muxFermVec_complete env s a.ferms b.ferms va vb ha.2.2 hb.2.2) fun _ hf =>
  completeJudge.pure _ ⟨by rw [hp2]; split_ifs <;> [exact ha.1; exact hb.1], hp, hf⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup
