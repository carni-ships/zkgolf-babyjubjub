import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf

/-!
# Extra RNS Vector Primitives (`GF2RnsExtra`)

Provides:
- `constRns`: 0-cost constant `RnsVal`
- `muxRns`: 563-bit componentwise `muxWord` on `RnsVal`
- `rnsAdd`: componentwise RNS addition (`a + b`)
- `rnsSqr`: componentwise RNS squaring (`a * a`) using `sqrPow2Rows`/`sqrMersRows`/`sqrFermRows`
- `rnsMulConst`: componentwise constant multiplication (`c * a`) using `cmulPow2Rows`/`cmulMersRows`/`nafFermRows`
with full `cost`, `elab`, `checked`, `safe`, `sound`, and `complete` proofs.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsKara
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsNaf

set_option linter.unusedVariables false

private theorem count_add_zero (c : Count) : c + Count.zero = c := by cases c; rfl
private theorem count_add_mk (a₁ c₁ a₂ c₂ : ℕ) :
    (⟨a₁, c₁⟩ : Count) + ⟨a₂, c₂⟩ = ⟨a₁ + a₂, c₁ + c₂⟩ := rfl
private theorem reads_constWord (m w c : ℕ) : ReadsW m (constWord w c) :=
  fun i hi => by simp only [constWord, constBit, Vector.getElem_ofFn]; split_ifs <;> exact Reads.const m _
private theorem count_add_assoc (a b c : Count) : (a + b) + c = a + (b + c) := by
  cases a; cases b; cases c; change Count.mk _ _ = Count.mk _ _; simp [Nat.add_assoc]

/-! ## 1. `constRns` -/

def pairConst (c : ℕ) : (ws : List ℕ) → PairVec ws
  | [] => .nil
  | w :: ws => .cons (constWord w (c % (2 ^ w - 1))) (constWord (w + 1) (c % (2 ^ w + 1))) (pairConst c ws)

def fermConst (c : ℕ) : (ws : List ℕ) → FermVec ws
  | [] => .nil
  | w :: ws => .cons (constWord (w + 1) (c % (2 ^ w + 1))) (fermConst c ws)

def constRns (c : ℕ) : RnsVal where
  p2 := constWord pow2W (c % 2 ^ pow2W)
  pairs := pairConst c pairWs
  ferms := fermConst c fermWs

theorem pairConst_affine (c : ℕ) : ∀ ws, PairAffine (pairConst c ws)
  | [] => trivial
  | w :: ws => ⟨affine_constWord w _, affine_constWord (w + 1) _, pairConst_affine c ws⟩

theorem fermConst_affine (c : ℕ) : ∀ ws, FermAffine (fermConst c ws)
  | [] => trivial
  | w :: ws => ⟨affine_constWord (w + 1) _, fermConst_affine c ws⟩

theorem constRns_affine (c : ℕ) : RnsAffine (constRns c) :=
  ⟨affine_constWord pow2W _, pairConst_affine c pairWs, fermConst_affine c fermWs⟩

theorem pairConst_reads (m c : ℕ) : ∀ ws, PairReads m (pairConst c ws)
  | [] => trivial
  | w :: ws => ⟨reads_constWord m w _, reads_constWord m (w + 1) _, pairConst_reads m c ws⟩

theorem fermConst_reads (m c : ℕ) : ∀ ws, FermReads m (fermConst c ws)
  | [] => trivial
  | w :: ws => ⟨reads_constWord m (w + 1) _, fermConst_reads m c ws⟩

theorem constRns_reads (m c : ℕ) : RnsReads m (constRns c) :=
  ⟨reads_constWord m pow2W _, pairConst_reads m c pairWs, fermConst_reads m c fermWs⟩

private theorem constWord_mod_pow2 (env : Environment K) (w c : ℕ) :
    (wordVal env (constWord w (c % 2 ^ w)) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .pow2 w : ℤ)] := by
  rw [wordVal_constWord, Nat.mod_mod]
  rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w)

private theorem constWord_mod_mers (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord w (c % (2 ^ w - 1))) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  have hm : 0 < 2 ^ w - 1 := modVal_pos .mers hw
  have hlt : c % (2 ^ w - 1) < 2 ^ w := lt_of_lt_of_le (Nat.mod_lt c hm) (Nat.sub_le _ _)
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w - 1)

private theorem constWord_mod_ferm (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (c : ℕ) :
    (wordVal env (constWord (w + 1) (c % (2 ^ w + 1))) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hm : 0 < 2 ^ w + 1 := by positivity
  have hpow : 2 ^ w + 1 ≤ 2 ^ (w + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide); omega
  have hlt : c % (2 ^ w + 1) < 2 ^ (w + 1) := lt_of_lt_of_le (Nat.mod_lt c hm) hpow
  rw [wordVal_constWord, Nat.mod_eq_of_lt hlt]
  rw [Int.ModEq]; exact_mod_cast Nat.mod_mod c (2 ^ w + 1)

theorem pairConst_represents (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws), PairRepresents env (pairConst c ws) (c : ℤ)
  | [], _ => trivial
  | w :: ws, hws =>
    ⟨constWord_mod_mers env (hws w (List.mem_cons_self ..)) c,
     constWord_mod_ferm env (hws w (List.mem_cons_self ..)) c,
     pairConst_represents env c (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩

theorem fermConst_represents (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws), FermRepresents env (fermConst c ws) (c : ℤ)
  | [], _ => trivial
  | w :: ws, hws =>
    ⟨constWord_mod_ferm env (hws w (List.mem_cons_self ..)) c,
     fermConst_represents env c (fun u hu => hws u (List.mem_cons_of_mem w hu))⟩

theorem constRns_represents (env : Environment K) (c : ℕ) :
    RnsRepresents env (constRns c) (c : ℤ) :=
  ⟨constWord_mod_pow2 env pow2W c,
   pairConst_represents env c pairWs_pos,
   fermConst_represents env c fermWs_pos⟩

/-! ## 2. `muxRns` -/

def pairMux (sel : Wire) : {ws : List ℕ} → PairVec ws → PairVec ws → Circuit K (PairVec ws)
  | [], .nil, .nil => pure .nil
  | _ :: _, .cons am af ar, .cons bm bf br => do
    let m ← muxWord sel am bm
    let f ← muxWord sel af bf
    let rest ← pairMux sel ar br
    return .cons m f rest

def pairMuxWidth : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + (w + 1) + pairMuxWidth ws

theorem pairMux_cost (sel : Wire) : ∀ {ws : List ℕ} (a b : PairVec ws),
    CostIs (pairMux sel a b) ⟨pairMuxWidth ws, pairMuxWidth ws⟩
  | [], .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, .cons am af ar, .cons bm bf br =>
    costIs_eq
      (CostIs.bind (muxWord_cost sel am bm) fun _ =>
       CostIs.bind (muxWord_cost sel af bf) fun _ =>
       CostIs.bind (pairMux_cost sel ar br) fun _ => CostIs.pure _)
      (by simp [pairMuxWidth, count_add_mk, Count.zero, Nat.add_assoc])

theorem pairMux_elab (sel : Wire) : ∀ {ws : List ℕ} (a b : PairVec ws),
    ElabSpec (pairMux sel a b) (pairMuxWidth ws)
  | [], .nil, .nil => ElabSpec.pure _
  | w :: ws, .cons am af ar, .cons bm bf br =>
    ElabSpec.eq
      (ElabSpec.bind (muxWord_elab sel am bm) fun _ =>
       ElabSpec.bind (muxWord_elab sel af bf) fun _ =>
       ElabSpec.bind (pairMux_elab sel ar br) fun _ => ElabSpec.pure _)
      (by simp [pairMuxWidth, Nat.add_assoc])

theorem pairMux_checked {aff : Prop} (sel : Wire) (hsel : aff → Affine sel) :
    ∀ {ws : List ℕ} {a b : PairVec ws},
      (aff → PairAffine a) → (aff → PairAffine b) → Checked aff (pairMux sel a b) PairAffine
  | [], .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, .cons am af ar, .cons bm bf br, ha, hb =>
    Checked.bind (muxWord_checked sel am bm hsel (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hm =>
    Checked.bind (muxWord_checked sel af bf hsel (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hf =>
    Checked.bind (pairMux_checked sel hsel (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairMux_safe {n : ℕ} (sel : Wire) :
    ∀ {ws : List ℕ} {a b : PairVec ws},
      Reads n sel → PairReads n a → PairReads n b → Safe n (pairMux sel a b) (fun m v => PairReads m v)
  | [], .nil, .nil, _, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, .cons am af ar, .cons bm bf br, hsel, ha, hb =>
    Safe.bind (muxWord_safe sel am bm hsel ha.1 hb.1) fun _ hm1 m hm =>
    Safe.bind (muxWord_safe sel af bf (hsel.mono hm1)
      (fun i hi => (ha.2.1 i hi).mono hm1) (fun i hi => (hb.2.1 i hi).mono hm1)) fun _ hm2 f hf =>
    Safe.bind (pairMux_safe sel (hsel.mono (le_trans hm1 hm2))
      (pairReads_mono (le_trans hm1 hm2) ha.2.2)
      (pairReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       fun i hi => (hf i hi).mono (le_trans hm3 hm4),
       pairReads_mono hm4 hrest⟩

theorem pairMux_sound (env : Environment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env a va → PairRepresents env b vb →
      soundJudge env (pairMux sel a b)
        (fun r => PairRepresents env r (if sel.eval env = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | _ :: _, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    soundJudge.bind (muxWord_sound env sel am bm) fun m hm =>
    soundJudge.bind (muxWord_sound env sel af bf) fun f hf =>
    soundJudge.bind (pairMux_sound env sel ha.2.2 hb.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨by rw [hm]; split_ifs; exact ha.1; exact hb.1,
                       by rw [hf]; split_ifs; exact ha.2.1; exact hb.2.1, hrest⟩

theorem pairMux_complete (env : ProverEnvironment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      completeJudge env (pairMux sel a b)
        (fun r => PairRepresents env.toEnvironment r (if sel.eval env.toEnvironment = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | _ :: _, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    completeJudge.bind (muxWord_complete env sel am bm) fun m hm =>
    completeJudge.bind (muxWord_complete env sel af bf) fun f hf =>
    completeJudge.bind (pairMux_complete env sel ha.2.2 hb.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨by rw [hm]; split_ifs; exact ha.1; exact hb.1,
                          by rw [hf]; split_ifs; exact ha.2.1; exact hb.2.1, hrest⟩

def fermMux (sel : Wire) : {ws : List ℕ} → FermVec ws → FermVec ws → Circuit K (FermVec ws)
  | [], .nil, .nil => pure .nil
  | _ :: _, .cons af ar, .cons bf br => do
    let f ← muxWord sel af bf
    let rest ← fermMux sel ar br
    return .cons f rest

def fermMuxWidth : List ℕ → ℕ
  | [] => 0
  | w :: ws => (w + 1) + fermMuxWidth ws

theorem fermMux_cost (sel : Wire) : ∀ {ws : List ℕ} (a b : FermVec ws),
    CostIs (fermMux sel a b) ⟨fermMuxWidth ws, fermMuxWidth ws⟩
  | [], .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, .cons af ar, .cons bf br =>
    costIs_eq
      (CostIs.bind (muxWord_cost sel af bf) fun _ =>
       CostIs.bind (fermMux_cost sel ar br) fun _ => CostIs.pure _)
      (by simp [fermMuxWidth, count_add_mk, Count.zero, Nat.add_assoc])

theorem fermMux_elab (sel : Wire) : ∀ {ws : List ℕ} (a b : FermVec ws),
    ElabSpec (fermMux sel a b) (fermMuxWidth ws)
  | [], .nil, .nil => ElabSpec.pure _
  | w :: ws, .cons af ar, .cons bf br =>
    ElabSpec.eq
      (ElabSpec.bind (muxWord_elab sel af bf) fun _ =>
       ElabSpec.bind (fermMux_elab sel ar br) fun _ => ElabSpec.pure _)
      (by simp [fermMuxWidth, Nat.add_assoc])

theorem fermMux_checked {aff : Prop} (sel : Wire) (hsel : aff → Affine sel) :
    ∀ {ws : List ℕ} {a b : FermVec ws},
      (aff → FermAffine a) → (aff → FermAffine b) → Checked aff (fermMux sel a b) FermAffine
  | [], .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, .cons af ar, .cons bf br, ha, hb =>
    Checked.bind (muxWord_checked sel af bf hsel (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hf =>
    Checked.bind (fermMux_checked sel hsel (fun h => (ha h).2) (fun h => (hb h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermMux_safe {n : ℕ} (sel : Wire) :
    ∀ {ws : List ℕ} {a b : FermVec ws},
      Reads n sel → FermReads n a → FermReads n b → Safe n (fermMux sel a b) (fun m v => FermReads m v)
  | [], .nil, .nil, _, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, .cons af ar, .cons bf br, hsel, ha, hb =>
    Safe.bind (muxWord_safe sel af bf hsel ha.1 hb.1) fun _ hm1 f hf =>
    Safe.bind (fermMux_safe sel (hsel.mono hm1)
      (fermReads_mono hm1 ha.2) (fermReads_mono hm1 hb.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermMux_sound (env : Environment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env a va → FermRepresents env b vb →
      soundJudge env (fermMux sel a b)
        (fun r => FermRepresents env r (if sel.eval env = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | _ :: _, .cons af ar, .cons bf br, va, vb, ha, hb =>
    soundJudge.bind (muxWord_sound env sel af bf) fun f hf =>
    soundJudge.bind (fermMux_sound env sel ha.2 hb.2) fun rest hrest =>
    soundJudge.pure _ ⟨by rw [hf]; split_ifs; exact ha.1; exact hb.1, hrest⟩

theorem fermMux_complete (env : ProverEnvironment K) (sel : Wire) :
    ∀ {ws : List ℕ} {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      completeJudge env (fermMux sel a b)
        (fun r => FermRepresents env.toEnvironment r (if sel.eval env.toEnvironment = 1 then va else vb))
  | [], .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | _ :: _, .cons af ar, .cons bf br, va, vb, ha, hb =>
    completeJudge.bind (muxWord_complete env sel af bf) fun f hf =>
    completeJudge.bind (fermMux_complete env sel ha.2 hb.2) fun rest hrest =>
    completeJudge.pure _ ⟨by rw [hf]; split_ifs; exact ha.1; exact hb.1, hrest⟩

def muxRns (sel : Wire) (a b : RnsVal) : Circuit K RnsVal := do
  let p2 ← muxWord sel a.p2 b.p2
  let pairs ← pairMux sel a.pairs b.pairs
  let ferms ← fermMux sel a.ferms b.ferms
  return ⟨p2, pairs, ferms⟩

def muxRnsWidth : ℕ := pow2W + pairMuxWidth pairWs + fermMuxWidth fermWs

theorem muxRns_cost (sel : Wire) (a b : RnsVal) :
    CostIs (muxRns sel a b) ⟨muxRnsWidth, muxRnsWidth⟩ :=
  costIs_eq
    (CostIs.bind (muxWord_cost sel a.p2 b.p2) fun _ =>
     CostIs.bind (pairMux_cost sel a.pairs b.pairs) fun _ =>
     CostIs.bind (fermMux_cost sel a.ferms b.ferms) fun _ => CostIs.pure _)
    (by simp [muxRnsWidth, count_add_mk, Count.zero, Nat.add_assoc])

theorem muxRns_elab (sel : Wire) (a b : RnsVal) :
    ElabSpec (muxRns sel a b) muxRnsWidth :=
  ElabSpec.eq
    (ElabSpec.bind (muxWord_elab sel a.p2 b.p2) fun _ =>
     ElabSpec.bind (pairMux_elab sel a.pairs b.pairs) fun _ =>
     ElabSpec.bind (fermMux_elab sel a.ferms b.ferms) fun _ => ElabSpec.pure _)
    (by simp [muxRnsWidth, Nat.add_assoc])

theorem muxRns_checked {aff : Prop} (sel : Wire) (a b : RnsVal)
    (hsel : aff → Affine sel) (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) :
    Checked aff (muxRns sel a b) RnsAffine :=
  Checked.bind (muxWord_checked sel a.p2 b.p2 hsel (fun h => (ha h).1) (fun h => (hb h).1)) fun _ hp2 =>
  Checked.bind (pairMux_checked sel hsel (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hpairs =>
  Checked.bind (fermMux_checked sel hsel (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem muxRns_safe {n : ℕ} (sel : Wire) (a b : RnsVal)
    (hsel : Reads n sel) (ha : RnsReads n a) (hb : RnsReads n b) :
    Safe n (muxRns sel a b) (fun m v => RnsReads m v) :=
  Safe.bind (muxWord_safe sel a.p2 b.p2 hsel ha.1 hb.1) fun _ hm1 p2 hp2 =>
  Safe.bind (pairMux_safe sel (hsel.mono hm1)
    (pairReads_mono hm1 ha.2.1) (pairReads_mono hm1 hb.2.1)) fun _ hm2 pairs hpairs =>
  Safe.bind (fermMux_safe sel (hsel.mono (le_trans hm1 hm2))
    (fermReads_mono (le_trans hm1 hm2) ha.2.2) (fermReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 ferms hferms =>
  Safe.pure _ fun _ hm4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
     pairReads_mono (le_trans hm3 hm4) hpairs,
     fermReads_mono hm4 hferms⟩

theorem muxRns_sound (env : Environment K) (sel : Wire) (a b : RnsVal) {va vb : ℤ}
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) :
    soundJudge env (muxRns sel a b)
      (fun r => RnsRepresents env r (if sel.eval env = 1 then va else vb)) :=
  soundJudge.bind (muxWord_sound env sel a.p2 b.p2) fun p2 hp2 =>
  soundJudge.bind (pairMux_sound env sel ha.2.1 hb.2.1) fun pairs hpairs =>
  soundJudge.bind (fermMux_sound env sel ha.2.2 hb.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨by rw [hp2]; split_ifs; exact ha.1; exact hb.1, hpairs, hferms⟩

theorem muxRns_complete (env : ProverEnvironment K) (sel : Wire) (a b : RnsVal) {va vb : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (muxRns sel a b)
      (fun r => RnsRepresents env.toEnvironment r (if sel.eval env.toEnvironment = 1 then va else vb)) :=
  completeJudge.bind (muxWord_complete env sel a.p2 b.p2) fun p2 hp2 =>
  completeJudge.bind (pairMux_complete env sel ha.2.1 hb.2.1) fun pairs hpairs =>
  completeJudge.bind (fermMux_complete env sel ha.2.2 hb.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨by rw [hp2]; split_ifs; exact ha.1; exact hb.1, hpairs, hferms⟩

/-! ## 3. `rnsAdd` (`a + b`) -/

private theorem affine_fermPosRows' {w : ℕ} {x : Word (w + 1)} (hx : GF2Core.AffineW x) :
    ∀ y ∈ fermPosRows x, GF2Core.AffineW y := by
  intro y hy
  simp only [fermPosRows, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · intro i hi; simpa [vpop] using hx i (by omega)
  · exact affine_bitScaleWord w (affine_add (affine_const 1) (hx w (by omega))) 1

private theorem reads_fermPosRows' {m w : ℕ} {x : Word (w + 1)} (hx : ReadsW m x) :
    ∀ y ∈ fermPosRows x, ReadsW m y := by
  intro y hy
  simp only [fermPosRows, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · intro i hi; simpa [vpop] using hx i (by omega)
  · exact reads_bitScaleWord w (Reads.add (Reads.const m 1) (hx w (by omega))) 1

private theorem listWordSum_fermPosRows' (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (x : Word (w + 1)) :
    listWordSum env (fermPosRows x) ≡ (wordVal env x : ℤ) + 1 [ZMOD (modVal .ferm w : ℤ)] := by
  simp only [fermPosRows, listWordSum, add_zero]
  have h0 : wordVal env (bit0Word w (1 + x[w])) = ((1 + x[w]).eval env).val :=
    wordVal_bit0Word env hw (1 + x[w])
  have h1 : (((1 + x[w]).eval env).val : ℤ) = 1 - ((x[w].eval env).val : ℤ) := by
    simp only [Expression.eval]
    rcases f2_cases (x[w].eval env) with h | h <;> rw [h] <;> decide
  rw [h0, h1]
  have hpop : wordVal env x = wordVal env (vpop x) + 2 ^ w * (x[w].eval env).val := by
    simpa [vpop] using wordVal_pop env x
  rw [hpop]
  push_cast
  have h2w : (2 ^ w : ℤ) ≡ -1 [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    simp only [modVal]; push_cast; ring
  have hterm : ((2 ^ w : ℤ) * ((x[w].eval env).val : ℤ)) ≡ -((x[w].eval env).val : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    simpa using h2w.mul_right ((x[w].eval env).val : ℤ)
  have hsum := ((Int.ModEq.refl (wordVal env (vpop x) : ℤ)).add hterm).add_right 1
  exact (by convert hsum.symm using 1; ring)

def pairAdd : {ws : List ℕ} → AllPos ws → PairVec ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil, .nil => pure .nil
  | _ :: _, hws, .cons am af ar, .cons bm bf br => do
    let m ← evalMersRows [am, bm] 0
    let f ← evalFermRows (fermPosRows af ++ fermPosRows bf) 2
    let rest ← pairAdd (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br
    return .cons m f rest

def pairAddCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalMersRowsCost w 2 0 + evalFermRowsCost w 4 2 + pairAddCost ws

def pairAddElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalMersRowsElab w 2 0 + evalFermRowsElab w 4 2 + pairAddElab ws

theorem pairAdd_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : PairVec ws),
    CostIs (pairAdd hws a b) (pairAddCost ws)
  | [], _, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar, .cons bm bf br =>
    costIs_eq
      (CostIs.bind (evalMersRows_cost [am, bm] 0) fun _ =>
       CostIs.bind (evalFermRows_cost (fermPosRows af ++ fermPosRows bf) 2) fun _ =>
       CostIs.bind (pairAdd_cost _ ar br) fun _ => CostIs.pure _)
      (by simp [pairAddCost, fermPosRows, count_add_zero, count_add_assoc])

theorem pairAdd_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : PairVec ws),
    ElabSpec (pairAdd hws a b) (pairAddElab ws)
  | [], _, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar, .cons bm bf br =>
    ElabSpec.eq
      (ElabSpec.bind (evalMersRows_elab [am, bm] 0) fun _ =>
       ElabSpec.bind (evalFermRows_elab (fermPosRows af ++ fermPosRows bf) 2) fun _ =>
       ElabSpec.bind (pairAdd_elab _ ar br) fun _ => ElabSpec.pure _)
      (by simp [pairAddElab, fermPosRows, Nat.add_assoc])

theorem pairAdd_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws},
      (aff → PairAffine a) → (aff → PairAffine b) → Checked aff (pairAdd hws a b) PairAffine
  | [], _, .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons am af ar, .cons bm bf br, ha, hb =>
    Checked.bind (evalMersRows_checked [am, bm] 0 fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact (ha h).1; exact (hb h).1) fun _ hm =>
    Checked.bind (evalFermRows_checked (fermPosRows af ++ fermPosRows bf) 2 fun h x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx; exact affine_fermPosRows' (ha h).2.1 x hx; exact affine_fermPosRows' (hb h).2.1 x hx) fun _ hf =>
    Checked.bind (pairAdd_checked _ (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairAdd_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws},
      PairReads n a → PairReads n b → Safe n (pairAdd hws a b) (fun m v => PairReads m v)
  | [], _, .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons am af ar, .cons bm bf br, ha, hb =>
    Safe.bind (evalMersRows_safe [am, bm] 0 fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact ha.1; exact hb.1) fun _ hm1 m hm =>
    Safe.bind (evalFermRows_safe (fermPosRows af ++ fermPosRows bf) 2 fun x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact reads_fermPosRows' (fun i hi => (ha.2.1 i hi).mono hm1) x hx
      · exact reads_fermPosRows' (fun i hi => (hb.2.1 i hi).mono hm1) x hx) fun _ hm2 f hf =>
    Safe.bind (pairAdd_safe _ (pairReads_mono (le_trans hm1 hm2) ha.2.2)
      (pairReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       fun i hi => (hf i hi).mono (le_trans hm3 hm4),
       pairReads_mono hm4 hrest⟩

private theorem pairAdd_mers_step (env : Environment K) {w : ℕ} {am bm : Word w} {va vb : ℤ}
    (ha : (wordVal env am : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)])
    (hb : (wordVal env bm : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env [am, bm] - 0 ≡ va + vb [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum, add_zero, sub_zero]
  exact ha.add hb

private theorem pairAdd_ferm_step (env : Environment K) {w : ℕ} (hw : 1 ≤ w) {af bf : Word (w + 1)} {va vb : ℤ}
    (ha : (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env bf : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (fermPosRows af ++ fermPosRows bf) - 2 ≡ va + vb [ZMOD (modVal .ferm w : ℤ)] := by
  rw [listWordSum_append]
  have h1 := ((listWordSum_fermPosRows' env hw af).trans (ha.add_right 1)).add
    ((listWordSum_fermPosRows' env hw bf).trans (hb.add_right 1))
  have h2 := h1.sub_right 2
  convert h2 using 1; ring

theorem pairAdd_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env a va → PairRepresents env b vb →
      soundJudge env (pairAdd hws a b) (fun r => PairRepresents env r (va + vb))
  | [], _, .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) [am, bm] 0) fun m hm =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 2) fun f hf =>
    soundJudge.bind (pairAdd_sound env _ ha.2.2 hb.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨hm.trans (pairAdd_mers_step env ha.1 hb.1),
                       hf.trans (pairAdd_ferm_step env (hws w (List.mem_cons_self ..)) ha.2.1 hb.2.1), hrest⟩

theorem pairAdd_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      completeJudge env (pairAdd hws a b) (fun r => PairRepresents env.toEnvironment r (va + vb))
  | [], _, .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) [am, bm] 0) fun m hm =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 2) fun f hf =>
    completeJudge.bind (pairAdd_complete env _ ha.2.2 hb.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨hm.trans (pairAdd_mers_step env.toEnvironment ha.1 hb.1),
                          hf.trans (pairAdd_ferm_step env.toEnvironment (hws w (List.mem_cons_self ..)) ha.2.1 hb.2.1), hrest⟩

def fermAdd : {ws : List ℕ} → AllPos ws → FermVec ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil, .nil => pure .nil
  | _ :: _, hws, .cons af ar, .cons bf br => do
    let f ← evalFermRows (fermPosRows af ++ fermPosRows bf) 2
    let rest ← fermAdd (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br
    return .cons f rest

def fermAddCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalFermRowsCost w 4 2 + fermAddCost ws

def fermAddElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalFermRowsElab w 4 2 + fermAddElab ws

theorem fermAdd_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : FermVec ws),
    CostIs (fermAdd hws a b) (fermAddCost ws)
  | [], _, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar, .cons bf br =>
    costIs_eq
      (CostIs.bind (evalFermRows_cost (fermPosRows af ++ fermPosRows bf) 2) fun _ =>
       CostIs.bind (fermAdd_cost _ ar br) fun _ => CostIs.pure _)
      (by simp [fermAddCost, fermPosRows, count_add_zero, count_add_assoc])

theorem fermAdd_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : FermVec ws),
    ElabSpec (fermAdd hws a b) (fermAddElab ws)
  | [], _, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar, .cons bf br =>
    ElabSpec.eq
      (ElabSpec.bind (evalFermRows_elab (fermPosRows af ++ fermPosRows bf) 2) fun _ =>
       ElabSpec.bind (fermAdd_elab _ ar br) fun _ => ElabSpec.pure _)
      (by simp [fermAddElab, fermPosRows, Nat.add_assoc])

theorem fermAdd_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws},
      (aff → FermAffine a) → (aff → FermAffine b) → Checked aff (fermAdd hws a b) FermAffine
  | [], _, .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons af ar, .cons bf br, ha, hb =>
    Checked.bind (evalFermRows_checked (fermPosRows af ++ fermPosRows bf) 2 fun h x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx; exact affine_fermPosRows' (ha h).1 x hx; exact affine_fermPosRows' (hb h).1 x hx) fun _ hf =>
    Checked.bind (fermAdd_checked _ (fun h => (ha h).2) (fun h => (hb h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermAdd_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws},
      FermReads n a → FermReads n b → Safe n (fermAdd hws a b) (fun m v => FermReads m v)
  | [], _, .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons af ar, .cons bf br, ha, hb =>
    Safe.bind (evalFermRows_safe (fermPosRows af ++ fermPosRows bf) 2 fun x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx; exact reads_fermPosRows' ha.1 x hx; exact reads_fermPosRows' hb.1 x hx) fun _ hm1 f hf =>
    Safe.bind (fermAdd_safe _ (fermReads_mono hm1 ha.2) (fermReads_mono hm1 hb.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermAdd_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env a va → FermRepresents env b vb →
      soundJudge env (fermAdd hws a b) (fun r => FermRepresents env r (va + vb))
  | [], _, .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons af ar, .cons bf br, va, vb, ha, hb =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 2) fun f hf =>
    soundJudge.bind (fermAdd_sound env _ ha.2 hb.2) fun rest hrest =>
    soundJudge.pure _ ⟨hf.trans (pairAdd_ferm_step env (hws w (List.mem_cons_self ..)) ha.1 hb.1), hrest⟩

theorem fermAdd_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      completeJudge env (fermAdd hws a b) (fun r => FermRepresents env.toEnvironment r (va + vb))
  | [], _, .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons af ar, .cons bf br, va, vb, ha, hb =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 2) fun f hf =>
    completeJudge.bind (fermAdd_complete env _ ha.2 hb.2) fun rest hrest =>
    completeJudge.pure _ ⟨hf.trans (pairAdd_ferm_step env.toEnvironment (hws w (List.mem_cons_self ..)) ha.1 hb.1), hrest⟩

def rnsAdd (a b : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2Rows [a.p2, b.p2] 0
  let pairs ← pairAdd pairWs_pos a.pairs b.pairs
  let ferms ← fermAdd fermWs_pos a.ferms b.ferms
  return ⟨p2, pairs, ferms⟩

def rnsAddCost : Count := evalPow2RowsCost pow2W 2 0 + pairAddCost pairWs + fermAddCost fermWs
def rnsAddElab : ℕ := evalPow2RowsElab pow2W 2 0 + pairAddElab pairWs + fermAddElab fermWs

theorem rnsAdd_cost (a b : RnsVal) : CostIs (rnsAdd a b) rnsAddCost :=
  costIs_eq
    (CostIs.bind (evalPow2Rows_cost [a.p2, b.p2] 0) fun _ =>
     CostIs.bind (pairAdd_cost pairWs_pos a.pairs b.pairs) fun _ =>
     CostIs.bind (fermAdd_cost fermWs_pos a.ferms b.ferms) fun _ => CostIs.pure _)
    (by simp [rnsAddCost, count_add_zero, count_add_assoc])

theorem rnsAdd_elab (a b : RnsVal) : ElabSpec (rnsAdd a b) rnsAddElab :=
  ElabSpec.eq
    (ElabSpec.bind (evalPow2Rows_elab [a.p2, b.p2] 0) fun _ =>
     ElabSpec.bind (pairAdd_elab pairWs_pos a.pairs b.pairs) fun _ =>
     ElabSpec.bind (fermAdd_elab fermWs_pos a.ferms b.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsAddElab, Nat.add_assoc])

theorem rnsAdd_checked {aff : Prop} {a b : RnsVal}
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) :
    Checked aff (rnsAdd a b) RnsAffine :=
  Checked.bind (evalPow2Rows_checked [a.p2, b.p2] 0 fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact (ha h).1; exact (hb h).1) fun _ hp2 =>
  Checked.bind (pairAdd_checked pairWs_pos (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hpairs =>
  Checked.bind (fermAdd_checked fermWs_pos (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsAdd_safe {n : ℕ} {a b : RnsVal} (ha : RnsReads n a) (hb : RnsReads n b) :
    Safe n (rnsAdd a b) (fun m v => RnsReads m v) :=
  Safe.bind (evalPow2Rows_safe [a.p2, b.p2] 0 fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact ha.1; exact hb.1) fun _ hm1 p2 hp2 =>
  Safe.bind (pairAdd_safe pairWs_pos (pairReads_mono hm1 ha.2.1) (pairReads_mono hm1 hb.2.1)) fun _ hm2 pairs hpairs =>
  Safe.bind (fermAdd_safe fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)
    (fermReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 ferms hferms =>
  Safe.pure _ fun _ hm4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
     pairReads_mono (le_trans hm3 hm4) hpairs,
     fermReads_mono hm4 hferms⟩

theorem rnsAdd_sound (env : Environment K) {a b : RnsVal} {va vb : ℤ}
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) :
    soundJudge env (rnsAdd a b) (fun r => RnsRepresents env r (va + vb)) :=
  soundJudge.bind (evalPow2Rows_sound env pow2W_pos [a.p2, b.p2] 0) fun p2 hp2 =>
  soundJudge.bind (pairAdd_sound env pairWs_pos ha.2.1 hb.2.1) fun pairs hpairs =>
  soundJudge.bind (fermAdd_sound env fermWs_pos ha.2.2 hb.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨hp2.trans (by simp only [listWordSum, add_zero, sub_zero]; exact ha.1.add hb.1),
                     hpairs, hferms⟩

theorem rnsAdd_complete (env : ProverEnvironment K) {a b : RnsVal} {va vb : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (rnsAdd a b) (fun r => RnsRepresents env.toEnvironment r (va + vb)) :=
  completeJudge.bind (evalPow2Rows_complete env pow2W_pos [a.p2, b.p2] 0) fun p2 hp2 =>
  completeJudge.bind (pairAdd_complete env pairWs_pos ha.2.1 hb.2.1) fun pairs hpairs =>
  completeJudge.bind (fermAdd_complete env fermWs_pos ha.2.2 hb.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨hp2.trans (by simp only [listWordSum, add_zero, sub_zero]; exact ha.1.add hb.1),
                        hpairs, hferms⟩

/-! ## 4. `rnsSqr` (`a * a`) -/

def pairSqr : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | w :: _, hws, .cons am af ar => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let mrows ← xorSqrMersRows hw am
    let m ← evalMersRows mrows 0
    let frows ← signedSqrFermRows hw af
    let f ← evalFermRows frows (signedSqrFermBias w)
    let rest ← pairSqr (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons m f rest

def pairSqrCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws =>
    ⟨0, 0⟩ + evalMersRowsCost w (xorSqrMersRowCount w) 0 +
    ⟨2, 2⟩ + evalFermRowsCost w (signedSqrFermRowCount w) (signedSqrFermBias w) +
    pairSqrCost ws

def pairSqrElab : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    0 + evalMersRowsElab w (xorSqrMersRowCount w) 0 +
    (2) + evalFermRowsElab w (signedSqrFermRowCount w) (signedSqrFermBias w) +
    pairSqrElab ws

theorem pairSqr_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    CostIs (pairSqr hws a) (pairSqrCost ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq
      (costIs_bind_pred (xorSqrMersRows_cost hw am) (xorSqrMersRows_output_len hw am) fun mrows hml =>
       CostIs.bind (costIs_eq (c₂ := evalMersRowsCost w (xorSqrMersRowCount w) 0) (evalMersRows_cost mrows 0) (by simp [hml])) fun _ =>
       costIs_bind_pred (signedSqrFermRows_cost hw af) (signedSqrFermRows_output_len hw af) fun frows hfl =>
       CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (signedSqrFermRowCount w) (signedSqrFermBias w)) (evalFermRows_cost frows (signedSqrFermBias w)) (by simp [hfl])) fun _ =>
       CostIs.bind (pairSqr_cost _ ar) fun _ => CostIs.pure _)
      (by simp [pairSqrCost, count_add_zero, count_add_assoc])

theorem pairSqr_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    ElabSpec (pairSqr hws a) (pairSqrElab ws)
  | [], _, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ElabSpec.eq
      (elabSpec_bind_pred (xorSqrMersRows_elab hw am) (xorSqrMersRows_output_len hw am) fun mrows hml =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalMersRowsElab w (xorSqrMersRowCount w) 0) (evalMersRows_elab mrows 0) (by simp [hml])) fun _ =>
       elabSpec_bind_pred (signedSqrFermRows_elab hw af) (signedSqrFermRows_output_len hw af) fun frows hfl =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (signedSqrFermRowCount w) (signedSqrFermBias w)) (evalFermRows_elab frows (signedSqrFermBias w)) (by simp [hfl])) fun _ =>
       ElabSpec.bind (pairSqr_elab _ ar) fun _ => ElabSpec.pure _)
      (by simp [pairSqrElab, Nat.add_assoc])

theorem pairSqr_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairSqr hws a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: _, hws, .cons am af ar, ha =>
    Checked.bind (xorSqrMersRows_checked (hws w (List.mem_cons_self ..)) am (fun h => (ha h).1)) fun mrows hmrows =>
    Checked.bind (evalMersRows_checked mrows 0 fun h x hx => (hmrows h).2 x hx) fun _ hm =>
    Checked.bind (signedSqrFermRows_checked (hws w (List.mem_cons_self ..)) af (fun h => (ha h).2.1)) fun frows hfrows =>
    Checked.bind (evalFermRows_checked frows (signedSqrFermBias w) fun h x hx => (hfrows h).2 x hx) fun _ hf =>
    Checked.bind (pairSqr_checked _ (fun h => (ha h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairSqr_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairSqr hws a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, hws, .cons am af ar, ha =>
    Safe.bind (xorSqrMersRows_safe (hws w (List.mem_cons_self ..)) am ha.1) fun _ hm1 mrows hmrows =>
    Safe.bind (evalMersRows_safe mrows 0 fun x hx => hmrows.2 x hx) fun _ hm2 m hm =>
    Safe.bind (signedSqrFermRows_safe (hws w (List.mem_cons_self ..)) af
      (fun i hi => (ha.2.1 i hi).mono (le_trans hm1 hm2))) fun _ hm3 frows hfrows =>
    Safe.bind (evalFermRows_safe frows (signedSqrFermBias w)
      fun x hx => hfrows.2 x hx) fun _ hm4 f hf =>
    Safe.bind (pairSqr_safe _ (pairReads_mono (le_trans hm1 (le_trans hm2 (le_trans hm3 hm4))) ha.2.2)) fun _ hm5 rest hrest =>
    Safe.pure _ fun _ hm6 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm3 (le_trans hm4 (le_trans hm5 hm6))),
       fun i hi => (hf i hi).mono (le_trans hm5 hm6),
       pairReads_mono hm6 hrest⟩

theorem pairSqr_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va → soundJudge env (pairSqr hws a) (fun r => PairRepresents env r (va * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    soundJudge.bind (xorSqrMersRows_sound env (hws w (List.mem_cons_self ..)) am) fun mrows hmrows =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) mrows 0) fun m hm =>
    soundJudge.bind (signedSqrFermRows_sound env (hws w (List.mem_cons_self ..)) af) fun frows hfrows =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) frows (signedSqrFermBias w)) fun f hf =>
    soundJudge.bind (pairSqr_sound env _ ha.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨hm.trans (by rw [sub_zero]; exact hmrows.2.trans (ha.1.mul ha.1)),
                       hf.trans (by have h := (hfrows.2.sub_right (signedSqrFermBias w)).trans (by simpa using (ha.2.1.mul ha.2.1)); exact h),
                       hrest⟩

theorem pairSqr_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairSqr hws a) (fun r => PairRepresents env.toEnvironment r (va * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    completeJudge.bind (xorSqrMersRows_complete env (hws w (List.mem_cons_self ..)) am) fun mrows hmrows =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) mrows 0) fun m hm =>
    completeJudge.bind (signedSqrFermRows_complete env (hws w (List.mem_cons_self ..)) af) fun frows hfrows =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) frows (signedSqrFermBias w)) fun f hf =>
    completeJudge.bind (pairSqr_complete env _ ha.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨hm.trans (by rw [sub_zero]; exact hmrows.2.trans (ha.1.mul ha.1)),
                          hf.trans (by have h := (hfrows.2.sub_right (signedSqrFermBias w)).trans (by simpa using (ha.2.1.mul ha.2.1)); exact h),
                          hrest⟩

def fermSqr : {ws : List ℕ} → AllPos ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil => pure .nil
  | w :: _, hws, .cons af ar => do
    let hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    let frows ← signedSqrFermRows hw af
    let f ← evalFermRows frows (signedSqrFermBias w)
    let rest ← fermSqr (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons f rest

def fermSqrCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws =>
    ⟨2, 2⟩ + evalFermRowsCost w (signedSqrFermRowCount w) (signedSqrFermBias w) +
    fermSqrCost ws

def fermSqrElab : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    (2) + evalFermRowsElab w (signedSqrFermRowCount w) (signedSqrFermBias w) +
    fermSqrElab ws

theorem fermSqr_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    CostIs (fermSqr hws a) (fermSqrCost ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine costIs_eq
      (costIs_bind_pred (signedSqrFermRows_cost hw af) (signedSqrFermRows_output_len hw af) fun frows hfl =>
       CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (signedSqrFermRowCount w) (signedSqrFermBias w)) (evalFermRows_cost frows (signedSqrFermBias w)) (by simp [hfl])) fun _ =>
       CostIs.bind (fermSqr_cost _ ar) fun _ => CostIs.pure _)
      (by simp [fermSqrCost, count_add_zero, count_add_assoc])

theorem fermSqr_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    ElabSpec (fermSqr hws a) (fermSqrElab ws)
  | [], _, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar => by
    have hw : 1 ≤ w := hws w (List.mem_cons_self ..)
    refine ElabSpec.eq
      (elabSpec_bind_pred (signedSqrFermRows_elab hw af) (signedSqrFermRows_output_len hw af) fun frows hfl =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (signedSqrFermRowCount w) (signedSqrFermBias w)) (evalFermRows_elab frows (signedSqrFermBias w)) (by simp [hfl])) fun _ =>
       ElabSpec.bind (fermSqr_elab _ ar) fun _ => ElabSpec.pure _)
      (by simp [fermSqrElab, Nat.add_assoc])

theorem fermSqr_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermSqr hws a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: _, hws, .cons af ar, ha =>
    Checked.bind (signedSqrFermRows_checked (hws w (List.mem_cons_self ..)) af (fun h => (ha h).1)) fun frows hfrows =>
    Checked.bind (evalFermRows_checked frows (signedSqrFermBias w) fun h x hx => (hfrows h).2 x hx) fun _ hf =>
    Checked.bind (fermSqr_checked _ (fun h => (ha h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermSqr_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermSqr hws a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, hws, .cons af ar, ha =>
    Safe.bind (signedSqrFermRows_safe (hws w (List.mem_cons_self ..)) af ha.1) fun _ hm1 frows hfrows =>
    Safe.bind (evalFermRows_safe frows (signedSqrFermBias w) fun x hx => hfrows.2 x hx) fun _ hm2 f hf =>
    Safe.bind (fermSqr_safe _ (fermReads_mono (le_trans hm1 hm2) ha.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm3 hm4), fermReads_mono hm4 hrest⟩

theorem fermSqr_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va → soundJudge env (fermSqr hws a) (fun r => FermRepresents env r (va * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    soundJudge.bind (signedSqrFermRows_sound env (hws w (List.mem_cons_self ..)) af) fun frows hfrows =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) frows (signedSqrFermBias w)) fun f hf =>
    soundJudge.bind (fermSqr_sound env _ ha.2) fun rest hrest =>
    soundJudge.pure _ ⟨hf.trans (by have h := (hfrows.2.sub_right (signedSqrFermBias w)).trans (by simpa using (ha.1.mul ha.1)); exact h),
                       hrest⟩

theorem fermSqr_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermSqr hws a) (fun r => FermRepresents env.toEnvironment r (va * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    completeJudge.bind (signedSqrFermRows_complete env (hws w (List.mem_cons_self ..)) af) fun frows hfrows =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) frows (signedSqrFermBias w)) fun f hf =>
    completeJudge.bind (fermSqr_complete env _ ha.2) fun rest hrest =>
    completeJudge.pure _ ⟨hf.trans (by have h := (hfrows.2.sub_right (signedSqrFermBias w)).trans (by simpa using (ha.1.mul ha.1)); exact h),
                          hrest⟩

def rnsSqr (a : RnsVal) : Circuit K RnsVal := do
  let p2rows ← xorSqrPow2Rows a.p2
  let p2 ← evalPow2Rows p2rows 0
  let pairs ← pairSqr pairWs_pos a.pairs
  let ferms ← fermSqr fermWs_pos a.ferms
  return ⟨p2, pairs, ferms⟩

def rnsSqrCost : Count :=
  ⟨xorSqrPow2Cost pow2W, xorSqrPow2Cost pow2W⟩ +
  evalPow2RowsCost pow2W (xorSqrPow2RowCount pow2W) 0 +
  pairSqrCost pairWs + fermSqrCost fermWs

def rnsSqrElab : ℕ :=
  xorSqrPow2Cost pow2W +
  evalPow2RowsElab pow2W (xorSqrPow2RowCount pow2W) 0 +
  pairSqrElab pairWs + fermSqrElab fermWs

theorem rnsSqr_cost (a : RnsVal) : CostIs (rnsSqr a) rnsSqrCost :=
  costIs_eq
    (costIs_bind_pred (xorSqrPow2Rows_cost a.p2) (xorSqrPow2Rows_output_len a.p2) fun p2rows hpl =>
     CostIs.bind (costIs_eq (c₂ := evalPow2RowsCost pow2W (xorSqrPow2RowCount pow2W) 0) (evalPow2Rows_cost p2rows 0) (by simp [hpl])) fun _ =>
     CostIs.bind (pairSqr_cost pairWs_pos a.pairs) fun _ =>
     CostIs.bind (fermSqr_cost fermWs_pos a.ferms) fun _ => CostIs.pure _)
    (by simp [rnsSqrCost, count_add_zero, count_add_assoc])

theorem rnsSqr_elab (a : RnsVal) : ElabSpec (rnsSqr a) rnsSqrElab :=
  ElabSpec.eq
    (elabSpec_bind_pred (xorSqrPow2Rows_elab a.p2) (xorSqrPow2Rows_output_len a.p2) fun p2rows hpl =>
     ElabSpec.bind (ElabSpec.eq (l₂ := evalPow2RowsElab pow2W (xorSqrPow2RowCount pow2W) 0) (evalPow2Rows_elab p2rows 0) (by simp [hpl])) fun _ =>
     ElabSpec.bind (pairSqr_elab pairWs_pos a.pairs) fun _ =>
     ElabSpec.bind (fermSqr_elab fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsSqrElab, Nat.add_assoc])

theorem rnsSqr_checked {aff : Prop} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsSqr a) RnsAffine :=
  Checked.bind (xorSqrPow2Rows_checked a.p2 (fun h => (ha h).1)) fun p2rows hp2rows =>
  Checked.bind (evalPow2Rows_checked p2rows 0 fun h x hx => (hp2rows h).2 x hx) fun _ hp2 =>
  Checked.bind (pairSqr_checked pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
  Checked.bind (fermSqr_checked fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsSqr_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsSqr a) (fun m v => RnsReads m v) :=
  Safe.bind (xorSqrPow2Rows_safe a.p2 ha.1) fun _ hm1 p2rows hp2rows =>
  Safe.bind (evalPow2Rows_safe p2rows 0 fun x hx => hp2rows.2 x hx) fun _ hm2 p2 hp2 =>
  Safe.bind (pairSqr_safe pairWs_pos (pairReads_mono (le_trans hm1 hm2) ha.2.1)) fun _ hm3 pairs hpairs =>
  Safe.bind (fermSqr_safe fermWs_pos (fermReads_mono (le_trans hm1 (le_trans hm2 hm3)) ha.2.2)) fun _ hm4 ferms hferms =>
  Safe.pure _ fun _ hm5 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm3 (le_trans hm4 hm5)),
     pairReads_mono (le_trans hm4 hm5) hpairs,
     fermReads_mono hm5 hferms⟩

theorem rnsSqr_sound (env : Environment K) {a : RnsVal} {va : ℤ} (ha : RnsRepresents env a va) :
    soundJudge env (rnsSqr a) (fun r => RnsRepresents env r (va * va)) :=
  soundJudge.bind (xorSqrPow2Rows_sound env a.p2) fun p2rows hp2rows =>
  soundJudge.bind (evalPow2Rows_sound env pow2W_pos p2rows 0) fun p2 hp2 =>
  soundJudge.bind (pairSqr_sound env pairWs_pos ha.2.1) fun pairs hpairs =>
  soundJudge.bind (fermSqr_sound env fermWs_pos ha.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨hp2.trans (by rw [sub_zero]; exact hp2rows.2.trans (ha.1.mul ha.1)), hpairs, hferms⟩

theorem rnsSqr_complete (env : ProverEnvironment K) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSqr a) (fun r => RnsRepresents env.toEnvironment r (va * va)) :=
  completeJudge.bind (xorSqrPow2Rows_complete env a.p2) fun p2rows hp2rows =>
  completeJudge.bind (evalPow2Rows_complete env pow2W_pos p2rows 0) fun p2 hp2 =>
  completeJudge.bind (pairSqr_complete env pairWs_pos ha.2.1) fun pairs hpairs =>
  completeJudge.bind (fermSqr_complete env fermWs_pos ha.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨hp2.trans (by rw [sub_zero]; exact hp2rows.2.trans (ha.1.mul ha.1)), hpairs, hferms⟩

/-! ## 5. `rnsMulConst` (`c * a`) -/

def pairMulConst (c : ℕ) : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | w :: _, hws, .cons am af ar => do
    let m ← evalMersRows (nafMersRows c am) 0
    let f ← evalFermRows (nafFermRows c af) (nafFermBias w c)
    let rest ← pairMulConst c (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons m f rest

def pairMulConstCost (c : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws =>
    evalMersRowsCost w (nafMersRowCount w c) 0 +
    evalFermRowsCost w (nafFermRowCount w c) (nafFermBias w c) +
    pairMulConstCost c ws

def pairMulConstElab (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws =>
    evalMersRowsElab w (nafMersRowCount w c) 0 +
    evalFermRowsElab w (nafFermRowCount w c) (nafFermBias w c) +
    pairMulConstElab c ws

theorem pairMulConst_cost (c : ℕ) : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    CostIs (pairMulConst c hws a) (pairMulConstCost c ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar =>
    costIs_eq
      (CostIs.bind (costIs_eq (c₂ := evalMersRowsCost w (nafMersRowCount w c) 0)
        (evalMersRows_cost (nafMersRows c am) 0) (by simp [nafMersRows_len])) fun _ =>
       CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (nafFermRowCount w c) (nafFermBias w c))
        (evalFermRows_cost (nafFermRows c af) (nafFermBias w c)) (by simp [nafFermRows_len])) fun _ =>
       CostIs.bind (pairMulConst_cost c _ ar) fun _ => CostIs.pure _)
      (by simp [pairMulConstCost, count_add_zero, count_add_assoc])

theorem pairMulConst_elab (c : ℕ) : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    ElabSpec (pairMulConst c hws a) (pairMulConstElab c ws)
  | [], _, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar =>
    ElabSpec.eq
      (ElabSpec.bind (ElabSpec.eq (l₂ := evalMersRowsElab w (nafMersRowCount w c) 0)
        (evalMersRows_elab (nafMersRows c am) 0) (by simp [nafMersRows_len])) fun _ =>
       ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (nafFermRowCount w c) (nafFermBias w c))
        (evalFermRows_elab (nafFermRows c af) (nafFermBias w c)) (by simp [nafFermRows_len])) fun _ =>
       ElabSpec.bind (pairMulConst_elab c _ ar) fun _ => ElabSpec.pure _)
      (by simp [pairMulConstElab, Nat.add_assoc])

theorem pairMulConst_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairMulConst c hws a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: _, hws, .cons am af ar, ha =>
    Checked.bind (evalMersRows_checked (nafMersRows c am) 0 fun h x hx => affine_nafMersRows c (ha h).1 x hx) fun _ hm =>
    Checked.bind (evalFermRows_checked (nafFermRows c af) (nafFermBias w c) fun h x hx => affine_nafFermRows c (ha h).2.1 x hx) fun _ hf =>
    Checked.bind (pairMulConst_checked c _ (fun h => (ha h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairMulConst_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairMulConst c hws a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, hws, .cons am af ar, ha =>
    Safe.bind (evalMersRows_safe (nafMersRows c am) 0 fun x hx => reads_nafMersRows c ha.1 x hx) fun _ hm1 m hm =>
    Safe.bind (evalFermRows_safe (nafFermRows c af) (nafFermBias w c) fun x hx =>
      reads_nafFermRows c (fun i hi => (ha.2.1 i hi).mono hm1) x hx) fun _ hm2 f hf =>
    Safe.bind (pairMulConst_safe c _ (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       fun i hi => (hf i hi).mono (le_trans hm3 hm4),
       pairReads_mono hm4 hrest⟩

theorem pairMulConst_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va → soundJudge env (pairMulConst c hws a) (fun r => PairRepresents env r ((c : ℤ) * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) (nafMersRows c am) 0) fun m hm =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) (nafFermRows c af) (nafFermBias w c)) fun f hf =>
    soundJudge.bind (pairMulConst_sound env c _ ha.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨hm.trans (by rw [sub_zero]; exact (listWordSum_nafMersRows env (hws w (List.mem_cons_self ..)) c am).trans (ha.1.mul_left (c : ℤ))),
                       hf.trans (by
                         have h1 := (listWordSum_nafFermRows env (hws w (List.mem_cons_self ..)) c af).sub_right (nafFermBias w c)
                         have h2 : (c : ℤ) * (wordVal env af : ℤ) + nafFermBias w c - nafFermBias w c = (c : ℤ) * (wordVal env af : ℤ) := by ring
                         rw [h2] at h1
                         exact h1.trans (ha.2.1.mul_left (c : ℤ))),
                       hrest⟩

theorem pairMulConst_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairMulConst c hws a) (fun r => PairRepresents env.toEnvironment r ((c : ℤ) * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) (nafMersRows c am) 0) fun m hm =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) (nafFermRows c af) (nafFermBias w c)) fun f hf =>
    completeJudge.bind (pairMulConst_complete env c _ ha.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨hm.trans (by rw [sub_zero]; exact (listWordSum_nafMersRows env.toEnvironment (hws w (List.mem_cons_self ..)) c am).trans (ha.1.mul_left (c : ℤ))),
                          hf.trans (by
                            have h1 := (listWordSum_nafFermRows env.toEnvironment (hws w (List.mem_cons_self ..)) c af).sub_right (nafFermBias w c)
                            have h2 : (c : ℤ) * (wordVal env.toEnvironment af : ℤ) + nafFermBias w c - nafFermBias w c = (c : ℤ) * (wordVal env.toEnvironment af : ℤ) := by ring
                            rw [h2] at h1
                            exact h1.trans (ha.2.1.mul_left (c : ℤ))),
                          hrest⟩

def fermMulConst (c : ℕ) : {ws : List ℕ} → AllPos ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil => pure .nil
  | w :: _, hws, .cons af ar => do
    let f ← evalFermRows (nafFermRows c af) (nafFermBias w c)
    let rest ← fermMulConst c (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons f rest

def fermMulConstCost (c : ℕ) : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalFermRowsCost w (nafFermRowCount w c) (nafFermBias w c) + fermMulConstCost c ws

def fermMulConstElab (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalFermRowsElab w (nafFermRowCount w c) (nafFermBias w c) + fermMulConstElab c ws

theorem fermMulConst_cost (c : ℕ) : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    CostIs (fermMulConst c hws a) (fermMulConstCost c ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar =>
    costIs_eq
      (CostIs.bind (costIs_eq (c₂ := evalFermRowsCost w (nafFermRowCount w c) (nafFermBias w c))
        (evalFermRows_cost (nafFermRows c af) (nafFermBias w c)) (by simp [nafFermRows_len])) fun _ =>
       CostIs.bind (fermMulConst_cost c _ ar) fun _ => CostIs.pure _)
      (by simp [fermMulConstCost, count_add_zero, count_add_assoc])

theorem fermMulConst_elab (c : ℕ) : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    ElabSpec (fermMulConst c hws a) (fermMulConstElab c ws)
  | [], _, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar =>
    ElabSpec.eq
      (ElabSpec.bind (ElabSpec.eq (l₂ := evalFermRowsElab w (nafFermRowCount w c) (nafFermBias w c))
        (evalFermRows_elab (nafFermRows c af) (nafFermBias w c)) (by simp [nafFermRows_len])) fun _ =>
       ElabSpec.bind (fermMulConst_elab c _ ar) fun _ => ElabSpec.pure _)
      (by simp [fermMulConstElab, Nat.add_assoc])

theorem fermMulConst_checked {aff : Prop} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermMulConst c hws a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | w :: _, hws, .cons af ar, ha =>
    Checked.bind (evalFermRows_checked (nafFermRows c af) (nafFermBias w c) fun h x hx => affine_nafFermRows c (ha h).1 x hx) fun _ hf =>
    Checked.bind (fermMulConst_checked c _ (fun h => (ha h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermMulConst_safe {n : ℕ} (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermMulConst c hws a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | w :: _, hws, .cons af ar, ha =>
    Safe.bind (evalFermRows_safe (nafFermRows c af) (nafFermBias w c) fun x hx => reads_nafFermRows c ha.1 x hx) fun _ hm1 f hf =>
    Safe.bind (fermMulConst_safe c _ (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermMulConst_sound (env : Environment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va → soundJudge env (fermMulConst c hws a) (fun r => FermRepresents env r ((c : ℤ) * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) (nafFermRows c af) (nafFermBias w c)) fun f hf =>
    soundJudge.bind (fermMulConst_sound env c _ ha.2) fun rest hrest =>
    soundJudge.pure _ ⟨hf.trans (by
      have h1 := (listWordSum_nafFermRows env (hws w (List.mem_cons_self ..)) c af).sub_right (nafFermBias w c)
      have h2 : (c : ℤ) * (wordVal env af : ℤ) + nafFermBias w c - nafFermBias w c = (c : ℤ) * (wordVal env af : ℤ) := by ring
      rw [h2] at h1
      exact h1.trans (ha.1.mul_left (c : ℤ))), hrest⟩

theorem fermMulConst_complete (env : ProverEnvironment K) (c : ℕ) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermMulConst c hws a) (fun r => FermRepresents env.toEnvironment r ((c : ℤ) * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) (nafFermRows c af) (nafFermBias w c)) fun f hf =>
    completeJudge.bind (fermMulConst_complete env c _ ha.2) fun rest hrest =>
    completeJudge.pure _ ⟨hf.trans (by
      have h1 := (listWordSum_nafFermRows env.toEnvironment (hws w (List.mem_cons_self ..)) c af).sub_right (nafFermBias w c)
      have h2 : (c : ℤ) * (wordVal env.toEnvironment af : ℤ) + nafFermBias w c - nafFermBias w c = (c : ℤ) * (wordVal env.toEnvironment af : ℤ) := by ring
      rw [h2] at h1
      exact h1.trans (ha.1.mul_left (c : ℤ))), hrest⟩

attribute [local irreducible] pow2W

def rnsMulConst (c : ℕ) (a : RnsVal) : Circuit K RnsVal := do
  let p2 ← if nafPow2RowCount pow2W c < popcountBits c pow2W then
    evalPow2Rows (nafPow2Rows c a.p2) (nafPow2Bias pow2W c)
  else
    evalPow2Rows (cmulPow2Rows c a.p2) 0
  let pairs ← pairMulConst c pairWs_pos a.pairs
  let ferms ← fermMulConst c fermWs_pos a.ferms
  return ⟨p2, pairs, ferms⟩

def rnsMulConstCost (c : ℕ) : Count :=
  (if nafPow2RowCount pow2W c < popcountBits c pow2W then
    evalPow2RowsCost pow2W (nafPow2RowCount pow2W c) (nafPow2Bias pow2W c)
   else
    evalPow2RowsCost pow2W (popcountBits c pow2W) 0) +
  pairMulConstCost c pairWs + fermMulConstCost c fermWs

def rnsMulConstElab (c : ℕ) : ℕ :=
  (if nafPow2RowCount pow2W c < popcountBits c pow2W then
    evalPow2RowsElab pow2W (nafPow2RowCount pow2W c) (nafPow2Bias pow2W c)
   else
    evalPow2RowsElab pow2W (popcountBits c pow2W) 0) +
  pairMulConstElab c pairWs + fermMulConstElab c fermWs

theorem rnsMulConst_cost (c : ℕ) (a : RnsVal) : CostIs (rnsMulConst c a) (rnsMulConstCost c) := by
  unfold rnsMulConst rnsMulConstCost
  split_ifs with h
  · exact costIs_eq
      (CostIs.bind (costIs_eq (c₂ := evalPow2RowsCost pow2W (nafPow2RowCount pow2W c) (nafPow2Bias pow2W c))
        (evalPow2Rows_cost (nafPow2Rows c a.p2) (nafPow2Bias pow2W c)) (by simp [nafPow2Rows_len])) fun _ =>
       CostIs.bind (pairMulConst_cost c pairWs_pos a.pairs) fun _ =>
       CostIs.bind (fermMulConst_cost c fermWs_pos a.ferms) fun _ => CostIs.pure _)
      (by simp [count_add_zero, count_add_assoc])
  · exact costIs_eq
      (CostIs.bind (costIs_eq (c₂ := evalPow2RowsCost pow2W (popcountBits c pow2W) 0)
        (evalPow2Rows_cost (cmulPow2Rows c a.p2) 0) (by simp [cmulPow2Rows_len])) fun _ =>
       CostIs.bind (pairMulConst_cost c pairWs_pos a.pairs) fun _ =>
       CostIs.bind (fermMulConst_cost c fermWs_pos a.ferms) fun _ => CostIs.pure _)
      (by simp [count_add_zero, count_add_assoc])

theorem rnsMulConst_elab (c : ℕ) (a : RnsVal) : ElabSpec (rnsMulConst c a) (rnsMulConstElab c) := by
  unfold rnsMulConst rnsMulConstElab
  split_ifs with h
  · exact ElabSpec.eq
      (ElabSpec.bind (ElabSpec.eq (l₂ := evalPow2RowsElab pow2W (nafPow2RowCount pow2W c) (nafPow2Bias pow2W c))
        (evalPow2Rows_elab (nafPow2Rows c a.p2) (nafPow2Bias pow2W c)) (by simp [nafPow2Rows_len])) fun _ =>
       ElabSpec.bind (pairMulConst_elab c pairWs_pos a.pairs) fun _ =>
       ElabSpec.bind (fermMulConst_elab c fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
      (by simp [Nat.add_assoc])
  · exact ElabSpec.eq
      (ElabSpec.bind (ElabSpec.eq (l₂ := evalPow2RowsElab pow2W (popcountBits c pow2W) 0)
        (evalPow2Rows_elab (cmulPow2Rows c a.p2) 0) (by simp [cmulPow2Rows_len])) fun _ =>
       ElabSpec.bind (pairMulConst_elab c pairWs_pos a.pairs) fun _ =>
       ElabSpec.bind (fermMulConst_elab c fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
      (by simp [Nat.add_assoc])

theorem rnsMulConst_checked {aff : Prop} (c : ℕ) {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsMulConst c a) RnsAffine := by
  unfold rnsMulConst
  split_ifs
  · exact Checked.bind (evalPow2Rows_checked (nafPow2Rows c a.p2) (nafPow2Bias pow2W c) fun h x hx =>
      affine_nafPow2Rows c (ha h).1 x hx) fun _ hp2 =>
    Checked.bind (pairMulConst_checked c pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
    Checked.bind (fermMulConst_checked c fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
    Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩
  · exact Checked.bind (evalPow2Rows_checked (cmulPow2Rows c a.p2) 0 fun h x hx =>
      by unfold cmulPow2Rows at hx; exact affine_cmulPow2RowsAux c (ha h).1 pow2W le_rfl x hx) fun _ hp2 =>
    Checked.bind (pairMulConst_checked c pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
    Checked.bind (fermMulConst_checked c fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
    Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsMulConst_safe {n : ℕ} (c : ℕ) {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsMulConst c a) (fun m v => RnsReads m v) := by
  unfold rnsMulConst
  split_ifs
  · exact Safe.bind (evalPow2Rows_safe (nafPow2Rows c a.p2) (nafPow2Bias pow2W c) fun x hx =>
      reads_nafPow2Rows c ha.1 x hx) fun _ hm1 p2 hp2 =>
    Safe.bind (pairMulConst_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs =>
    Safe.bind (fermMulConst_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       pairReads_mono (le_trans hm3 hm4) hpairs,
       fermReads_mono hm4 hferms⟩
  · exact Safe.bind (evalPow2Rows_safe (cmulPow2Rows c a.p2) 0 fun x hx =>
      by unfold cmulPow2Rows at hx; exact reads_cmulPow2RowsAux c ha.1 pow2W le_rfl x hx) fun _ hm1 p2 hp2 =>
    Safe.bind (pairMulConst_safe c pairWs_pos (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hpairs =>
    Safe.bind (fermMulConst_safe c fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hferms =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       pairReads_mono (le_trans hm3 hm4) hpairs,
       fermReads_mono hm4 hferms⟩

theorem rnsMulConst_sound (env : Environment K) (c : ℕ) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsMulConst c a) (fun r => RnsRepresents env r ((c : ℤ) * va)) := by
  unfold rnsMulConst
  split_ifs
  · exact soundJudge.bind (evalPow2Rows_sound env pow2W_pos (nafPow2Rows c a.p2) (nafPow2Bias pow2W c)) fun p2 hp2 =>
    soundJudge.bind (pairMulConst_sound env c pairWs_pos ha.2.1) fun pairs hpairs =>
    soundJudge.bind (fermMulConst_sound env c fermWs_pos ha.2.2) fun ferms hferms =>
    soundJudge.pure _ ⟨hp2.trans ((listWordSum_nafPow2Rows env c a.p2).trans (ha.1.mul_left (c : ℤ))),
                       hpairs, hferms⟩
  · exact soundJudge.bind (evalPow2Rows_sound env pow2W_pos (cmulPow2Rows c a.p2) 0) fun p2 hp2 =>
    soundJudge.bind (pairMulConst_sound env c pairWs_pos ha.2.1) fun pairs hpairs =>
    soundJudge.bind (fermMulConst_sound env c fermWs_pos ha.2.2) fun ferms hferms =>
    soundJudge.pure _ ⟨hp2.trans (by rw [sub_zero]; exact (listWordSum_cmulPow2Rows env c a.p2).trans (ha.1.mul_left (c : ℤ))),
                       hpairs, hferms⟩

theorem rnsMulConst_complete (env : ProverEnvironment K) (c : ℕ) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsMulConst c a) (fun r => RnsRepresents env.toEnvironment r ((c : ℤ) * va)) := by
  unfold rnsMulConst
  split_ifs
  · exact completeJudge.bind (evalPow2Rows_complete env pow2W_pos (nafPow2Rows c a.p2) (nafPow2Bias pow2W c)) fun p2 hp2 =>
    completeJudge.bind (pairMulConst_complete env c pairWs_pos ha.2.1) fun pairs hpairs =>
    completeJudge.bind (fermMulConst_complete env c fermWs_pos ha.2.2) fun ferms hferms =>
    completeJudge.pure _ ⟨hp2.trans ((listWordSum_nafPow2Rows env.toEnvironment c a.p2).trans (ha.1.mul_left (c : ℤ))),
                          hpairs, hferms⟩
  · exact completeJudge.bind (evalPow2Rows_complete env pow2W_pos (cmulPow2Rows c a.p2) 0) fun p2 hp2 =>
    completeJudge.bind (pairMulConst_complete env c pairWs_pos ha.2.1) fun pairs hpairs =>
    completeJudge.bind (fermMulConst_complete env c fermWs_pos ha.2.2) fun ferms hferms =>
    completeJudge.pure _ ⟨hp2.trans (by rw [sub_zero]; exact (listWordSum_cmulPow2Rows env.toEnvironment c a.p2).trans (ha.1.mul_left (c : ℤ))),
                          hpairs, hferms⟩


/-! ## 6. `rnsAdd1` (`a + b + 1`) -/

def pairAdd1 : {ws : List ℕ} → AllPos ws → PairVec ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil, .nil => pure .nil
  | _ :: _, hws, .cons am af ar, .cons bm bf br => do
    let m ← evalMersRows [am, bm] (-1)
    let f ← evalFermRows (fermPosRows af ++ fermPosRows bf) 1
    let rest ← pairAdd1 (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br
    return .cons m f rest

def pairAdd1Cost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalMersRowsCost w 2 (-1) + evalFermRowsCost w 4 1 + pairAdd1Cost ws

def pairAdd1Elab : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalMersRowsElab w 2 (-1) + evalFermRowsElab w 4 1 + pairAdd1Elab ws

theorem pairAdd1_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : PairVec ws),
    CostIs (pairAdd1 hws a b) (pairAdd1Cost ws)
  | [], _, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar, .cons bm bf br =>
    costIs_eq
      (CostIs.bind (evalMersRows_cost [am, bm] (-1)) fun _ =>
       CostIs.bind (evalFermRows_cost (fermPosRows af ++ fermPosRows bf) 1) fun _ =>
       CostIs.bind (pairAdd1_cost _ ar br) fun _ => CostIs.pure _)
      (by simp [pairAdd1Cost, fermPosRows, count_add_zero, count_add_assoc])

theorem pairAdd1_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : PairVec ws),
    ElabSpec (pairAdd1 hws a b) (pairAdd1Elab ws)
  | [], _, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar, .cons bm bf br =>
    ElabSpec.eq
      (ElabSpec.bind (evalMersRows_elab [am, bm] (-1)) fun _ =>
       ElabSpec.bind (evalFermRows_elab (fermPosRows af ++ fermPosRows bf) 1) fun _ =>
       ElabSpec.bind (pairAdd1_elab _ ar br) fun _ => ElabSpec.pure _)
      (by simp [pairAdd1Elab, fermPosRows, Nat.add_assoc])

theorem pairAdd1_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws},
      (aff → PairAffine a) → (aff → PairAffine b) → Checked aff (pairAdd1 hws a b) PairAffine
  | [], _, .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons am af ar, .cons bm bf br, ha, hb =>
    Checked.bind (evalMersRows_checked [am, bm] (-1) fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact (ha h).1; exact (hb h).1) fun _ hm =>
    Checked.bind (evalFermRows_checked (fermPosRows af ++ fermPosRows bf) 1 fun h x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx; exact affine_fermPosRows' (ha h).2.1 x hx; exact affine_fermPosRows' (hb h).2.1 x hx) fun _ hf =>
    Checked.bind (pairAdd1_checked _ (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairAdd1_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws},
      PairReads n a → PairReads n b → Safe n (pairAdd1 hws a b) (fun m v => PairReads m v)
  | [], _, .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons am af ar, .cons bm bf br, ha, hb =>
    Safe.bind (evalMersRows_safe [am, bm] (-1) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl; exact ha.1; exact hb.1) fun _ hm1 m hm =>
    Safe.bind (evalFermRows_safe (fermPosRows af ++ fermPosRows bf) 1 fun x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact reads_fermPosRows' (fun i hi => (ha.2.1 i hi).mono hm1) x hx
      · exact reads_fermPosRows' (fun i hi => (hb.2.1 i hi).mono hm1) x hx) fun _ hm2 f hf =>
    Safe.bind (pairAdd1_safe _ (pairReads_mono (le_trans hm1 hm2) ha.2.2)
      (pairReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       fun i hi => (hf i hi).mono (le_trans hm3 hm4),
       pairReads_mono hm4 hrest⟩

private theorem pairAdd1_mers_step (env : Environment K) {w : ℕ} {am bm : Word w} {va vb : ℤ}
    (ha : (wordVal env am : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)])
    (hb : (wordVal env bm : ℤ) ≡ vb [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env [am, bm] - (-1) ≡ va + vb + 1 [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum, add_zero]
  have h := (ha.add hb).add_right 1
  convert h using 1 <;> ring

private theorem pairAdd1_ferm_step (env : Environment K) {w : ℕ} (hw : 1 ≤ w) {af bf : Word (w + 1)} {va vb : ℤ}
    (ha : (wordVal env af : ℤ) ≡ va [ZMOD (modVal .ferm w : ℤ)])
    (hb : (wordVal env bf : ℤ) ≡ vb [ZMOD (modVal .ferm w : ℤ)]) :
    listWordSum env (fermPosRows af ++ fermPosRows bf) - 1 ≡ va + vb + 1 [ZMOD (modVal .ferm w : ℤ)] := by
  rw [listWordSum_append]
  have h1 := ((listWordSum_fermPosRows' env hw af).trans (ha.add_right 1)).add
    ((listWordSum_fermPosRows' env hw bf).trans (hb.add_right 1))
  have h2 := h1.sub_right 1
  convert h2 using 1; ring

theorem pairAdd1_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env a va → PairRepresents env b vb →
      soundJudge env (pairAdd1 hws a b) (fun r => PairRepresents env r (va + vb + 1))
  | [], _, .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..)) [am, bm] (-1)) fun m hm =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 1) fun f hf =>
    soundJudge.bind (pairAdd1_sound env _ ha.2.2 hb.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨hm.trans (pairAdd1_mers_step env ha.1 hb.1),
                       hf.trans (pairAdd1_ferm_step env (hws w (List.mem_cons_self ..)) ha.2.1 hb.2.1), hrest⟩

theorem pairAdd1_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : PairVec ws} {va vb : ℤ},
      PairRepresents env.toEnvironment a va → PairRepresents env.toEnvironment b vb →
      completeJudge env (pairAdd1 hws a b) (fun r => PairRepresents env.toEnvironment r (va + vb + 1))
  | [], _, .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, .cons bm bf br, va, vb, ha, hb =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..)) [am, bm] (-1)) fun m hm =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 1) fun f hf =>
    completeJudge.bind (pairAdd1_complete env _ ha.2.2 hb.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨hm.trans (pairAdd1_mers_step env.toEnvironment ha.1 hb.1),
                          hf.trans (pairAdd1_ferm_step env.toEnvironment (hws w (List.mem_cons_self ..)) ha.2.1 hb.2.1), hrest⟩

def fermAdd1 : {ws : List ℕ} → AllPos ws → FermVec ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil, .nil => pure .nil
  | _ :: _, hws, .cons af ar, .cons bf br => do
    let f ← evalFermRows (fermPosRows af ++ fermPosRows bf) 1
    let rest ← fermAdd1 (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar br
    return .cons f rest

def fermAdd1Cost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalFermRowsCost w 4 1 + fermAdd1Cost ws

def fermAdd1Elab : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalFermRowsElab w 4 1 + fermAdd1Elab ws

theorem fermAdd1_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : FermVec ws),
    CostIs (fermAdd1 hws a b) (fermAdd1Cost ws)
  | [], _, .nil, .nil => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar, .cons bf br =>
    costIs_eq
      (CostIs.bind (evalFermRows_cost (fermPosRows af ++ fermPosRows bf) 1) fun _ =>
       CostIs.bind (fermAdd1_cost _ ar br) fun _ => CostIs.pure _)
      (by simp [fermAdd1Cost, fermPosRows, count_add_zero, count_add_assoc])

theorem fermAdd1_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a b : FermVec ws),
    ElabSpec (fermAdd1 hws a b) (fermAdd1Elab ws)
  | [], _, .nil, .nil => ElabSpec.pure _
  | w :: ws, hws, .cons af ar, .cons bf br =>
    ElabSpec.eq
      (ElabSpec.bind (evalFermRows_elab (fermPosRows af ++ fermPosRows bf) 1) fun _ =>
       ElabSpec.bind (fermAdd1_elab _ ar br) fun _ => ElabSpec.pure _)
      (by simp [fermAdd1Elab, fermPosRows, Nat.add_assoc])

theorem fermAdd1_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws},
      (aff → FermAffine a) → (aff → FermAffine b) → Checked aff (fermAdd1 hws a b) FermAffine
  | [], _, .nil, .nil, _, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons af ar, .cons bf br, ha, hb =>
    Checked.bind (evalFermRows_checked (fermPosRows af ++ fermPosRows bf) 1 fun h x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx; exact affine_fermPosRows' (ha h).1 x hx; exact affine_fermPosRows' (hb h).1 x hx) fun _ hf =>
    Checked.bind (fermAdd1_checked _ (fun h => (ha h).2) (fun h => (hb h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermAdd1_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws},
      FermReads n a → FermReads n b → Safe n (fermAdd1 hws a b) (fun m v => FermReads m v)
  | [], _, .nil, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons af ar, .cons bf br, ha, hb =>
    Safe.bind (evalFermRows_safe (fermPosRows af ++ fermPosRows bf) 1 fun x hx => by
      rw [List.mem_append] at hx
      rcases hx with hx | hx; exact reads_fermPosRows' ha.1 x hx; exact reads_fermPosRows' hb.1 x hx) fun _ hm1 f hf =>
    Safe.bind (fermAdd1_safe _ (fermReads_mono hm1 ha.2) (fermReads_mono hm1 hb.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermAdd1_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env a va → FermRepresents env b vb →
      soundJudge env (fermAdd1 hws a b) (fun r => FermRepresents env r (va + vb + 1))
  | [], _, .nil, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons af ar, .cons bf br, va, vb, ha, hb =>
    soundJudge.bind (evalFermRows_sound env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 1) fun f hf =>
    soundJudge.bind (fermAdd1_sound env _ ha.2 hb.2) fun rest hrest =>
    soundJudge.pure _ ⟨hf.trans (pairAdd1_ferm_step env (hws w (List.mem_cons_self ..)) ha.1 hb.1), hrest⟩

theorem fermAdd1_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a b : FermVec ws} {va vb : ℤ},
      FermRepresents env.toEnvironment a va → FermRepresents env.toEnvironment b vb →
      completeJudge env (fermAdd1 hws a b) (fun r => FermRepresents env.toEnvironment r (va + vb + 1))
  | [], _, .nil, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons af ar, .cons bf br, va, vb, ha, hb =>
    completeJudge.bind (evalFermRows_complete env (hws w (List.mem_cons_self ..)) (fermPosRows af ++ fermPosRows bf) 1) fun f hf =>
    completeJudge.bind (fermAdd1_complete env _ ha.2 hb.2) fun rest hrest =>
    completeJudge.pure _ ⟨hf.trans (pairAdd1_ferm_step env.toEnvironment (hws w (List.mem_cons_self ..)) ha.1 hb.1), hrest⟩

def rnsAdd1 (a b : RnsVal) : Circuit K RnsVal := do
  let p2 ← evalPow2Rows [a.p2, b.p2] (-1)
  let pairs ← pairAdd1 pairWs_pos a.pairs b.pairs
  let ferms ← fermAdd1 fermWs_pos a.ferms b.ferms
  return ⟨p2, pairs, ferms⟩

def rnsAdd1Cost : Count := evalPow2RowsCost pow2W 2 (-1) + pairAdd1Cost pairWs + fermAdd1Cost fermWs
def rnsAdd1Elab : ℕ := evalPow2RowsElab pow2W 2 (-1) + pairAdd1Elab pairWs + fermAdd1Elab fermWs

theorem rnsAdd1_cost (a b : RnsVal) : CostIs (rnsAdd1 a b) rnsAdd1Cost :=
  costIs_eq
    (CostIs.bind (evalPow2Rows_cost [a.p2, b.p2] (-1)) fun _ =>
     CostIs.bind (pairAdd1_cost pairWs_pos a.pairs b.pairs) fun _ =>
     CostIs.bind (fermAdd1_cost fermWs_pos a.ferms b.ferms) fun _ => CostIs.pure _)
    (by simp [rnsAdd1Cost, count_add_zero, count_add_assoc])

theorem rnsAdd1_elab (a b : RnsVal) : ElabSpec (rnsAdd1 a b) rnsAdd1Elab :=
  ElabSpec.eq
    (ElabSpec.bind (evalPow2Rows_elab [a.p2, b.p2] (-1)) fun _ =>
     ElabSpec.bind (pairAdd1_elab pairWs_pos a.pairs b.pairs) fun _ =>
     ElabSpec.bind (fermAdd1_elab fermWs_pos a.ferms b.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsAdd1Elab, Nat.add_assoc])

theorem rnsAdd1_checked {aff : Prop} {a b : RnsVal}
    (ha : aff → RnsAffine a) (hb : aff → RnsAffine b) :
    Checked aff (rnsAdd1 a b) RnsAffine :=
  Checked.bind (evalPow2Rows_checked [a.p2, b.p2] (-1) fun h x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact (ha h).1; exact (hb h).1) fun _ hp2 =>
  Checked.bind (pairAdd1_checked pairWs_pos (fun h => (ha h).2.1) (fun h => (hb h).2.1)) fun _ hpairs =>
  Checked.bind (fermAdd1_checked fermWs_pos (fun h => (ha h).2.2) (fun h => (hb h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨hp2 h, hpairs h, hferms h⟩

theorem rnsAdd1_safe {n : ℕ} {a b : RnsVal} (ha : RnsReads n a) (hb : RnsReads n b) :
    Safe n (rnsAdd1 a b) (fun m v => RnsReads m v) :=
  Safe.bind (evalPow2Rows_safe [a.p2, b.p2] (-1) fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact ha.1; exact hb.1) fun _ hm1 p2 hp2 =>
  Safe.bind (pairAdd1_safe pairWs_pos (pairReads_mono hm1 ha.2.1) (pairReads_mono hm1 hb.2.1)) fun _ hm2 pairs hpairs =>
  Safe.bind (fermAdd1_safe fermWs_pos (fermReads_mono (le_trans hm1 hm2) ha.2.2)
    (fermReads_mono (le_trans hm1 hm2) hb.2.2)) fun _ hm3 ferms hferms =>
  Safe.pure _ fun _ hm4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
     pairReads_mono (le_trans hm3 hm4) hpairs,
     fermReads_mono hm4 hferms⟩

theorem rnsAdd1_sound (env : Environment K) {a b : RnsVal} {va vb : ℤ}
    (ha : RnsRepresents env a va) (hb : RnsRepresents env b vb) :
    soundJudge env (rnsAdd1 a b) (fun r => RnsRepresents env r (va + vb + 1)) :=
  soundJudge.bind (evalPow2Rows_sound env pow2W_pos [a.p2, b.p2] (-1)) fun p2 hp2 =>
  soundJudge.bind (pairAdd1_sound env pairWs_pos ha.2.1 hb.2.1) fun pairs hpairs =>
  soundJudge.bind (fermAdd1_sound env fermWs_pos ha.2.2 hb.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨hp2.trans (by
    simp only [listWordSum, add_zero]
    have h := (ha.1.add hb.1).add_right 1
    convert h using 1 <;> ring),
    hpairs, hferms⟩

theorem rnsAdd1_complete (env : ProverEnvironment K) {a b : RnsVal} {va vb : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) (hb : RnsRepresents env.toEnvironment b vb) :
    completeJudge env (rnsAdd1 a b) (fun r => RnsRepresents env.toEnvironment r (va + vb + 1)) :=
  completeJudge.bind (evalPow2Rows_complete env pow2W_pos [a.p2, b.p2] (-1)) fun p2 hp2 =>
  completeJudge.bind (pairAdd1_complete env pairWs_pos ha.2.1 hb.2.1) fun pairs hpairs =>
  completeJudge.bind (fermAdd1_complete env fermWs_pos ha.2.2 hb.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨hp2.trans (by
    simp only [listWordSum, add_zero]
    have h := (ha.1.add hb.1).add_right 1
    convert h using 1 <;> ring),
    hpairs, hferms⟩


/-! ## 7. Fast `rnsMul2` (`2 * a`) -/

def fermMul2Row1 (w : ℕ) (hi : Wire) : Word w :=
  Vector.ofFn fun i : Fin w => if i.val = 0 then (0 : Wire) else hi

theorem affine_fermMul2Row1 (w : ℕ) {hi : Wire} (hhi : Affine hi) :
    GF2Core.AffineW (fermMul2Row1 w hi) := by
  intro i hi'
  simp only [fermMul2Row1, Vector.getElem_ofFn]
  split_ifs
  · exact affine_const 0
  · exact hhi

theorem reads_fermMul2Row1 {m : ℕ} (w : ℕ) {hi : Wire} (hhi : Reads m hi) :
    ReadsW m (fermMul2Row1 w hi) := by
  intro i hi'
  simp only [fermMul2Row1, Vector.getElem_ofFn]
  split_ifs
  · exact Reads.const m 0
  · exact hhi

private theorem wordVal_fermMul2Row1_zero (env : Environment K) (w : ℕ) {hi : Wire}
    (h0 : hi.eval env = 0) : wordVal env (fermMul2Row1 w hi) = 0 := by
  rw [wordVal_eq_sum_fin]
  apply Finset.sum_eq_zero; intro j _
  simp only [fermMul2Row1, Vector.getElem_ofFn]
  split_ifs <;> simp [h0, Expression.eval]

private theorem wordVal_fermMul2Row1_one (env : Environment K) {w : ℕ} (hw : 1 ≤ w) {hi : Wire}
    (h1 : hi.eval env = 1) : wordVal env (fermMul2Row1 w hi) = 2 ^ w - 2 := by
  rw [wordVal_eq_sum_fin]
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  simp only [fermMul2Row1, Vector.getElem_ofFn, Fin.val_zero, ↓reduceIte, Expression.eval,
    ZMod.val_zero, zero_mul, zero_add, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, h1]
  have h1v : (1 : K).val = 1 := rfl
  simp only [h1v, one_mul]
  have hgeom : ∀ m, ∑ j : Fin m, 2 ^ (j.val + 1) = 2 ^ (m + 1) - 2 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      have hp : 2 ≤ 2 ^ (m + 1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  exact hgeom n

def fermMul2Step {w : ℕ} (af : Word (w + 1)) : Circuit K (Word (w + 1)) := do
  let lo := vpop af
  let hi := af[w]
  let row0 := negRotl1 lo
  let row1 := fermMul2Row1 w hi
  let (sum, cout) ← rippleAddCin row0 row1 (0 : Wire)
  return sum.push (cout + ((1 : Wire) + hi))

theorem fermMul2Step_cost {w : ℕ} (af : Word (w + 1)) :
    CostIs (fermMul2Step af) ⟨w, w⟩ :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _)
    (by simp [count_add_zero])

theorem fermMul2Step_elab {w : ℕ} (af : Word (w + 1)) :
    ElabSpec (fermMul2Step af) w :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _)
    (by simp)

theorem fermMul2Step_checked {aff : Prop} {w : ℕ} (af : Word (w + 1))
    (haf : aff → GF2Core.AffineW af) :
    Checked aff (fermMul2Step af) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked (negRotl1 (vpop af)) (fermMul2Row1 w af[w]) (0 : Wire)
    (fun h => affine_negRotl1 (fun i hi => by simpa [vpop] using haf h i (by omega)))
    (fun h => affine_fermMul2Row1 w (haf h w (by omega)))
    (fun _ => affine_const 0)) fun _ hq =>
  Checked.pure _ fun h i hi => by
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq h).1 i hlt
    · have heq : i = w := by omega
      subst heq; simp only [Vector.getElem_push_eq]
      exact affine_add (hq h).2 (affine_add (affine_const 1) (haf h _ (by omega)))

theorem fermMul2Step_safe {n w : ℕ} (af : Word (w + 1)) (haf : ReadsW n af) :
    Safe n (fermMul2Step af) (fun m r => ReadsW m r) :=
  Safe.bind (rippleAddCin_safe (negRotl1 (vpop af)) (fermMul2Row1 w af[w]) (0 : Wire)
    (reads_negRotl1 (fun i hi => by simpa [vpop] using haf i (by omega)))
    (reads_fermMul2Row1 w (haf w (by omega)))
    (Reads.const n 0)) fun _ hm q hq =>
  Safe.pure _ fun _ hm2 i hi => by
    by_cases hlt : i < w
    · simpa [Vector.getElem_push_lt hlt] using (hq.1 i hlt).mono hm2
    · have heq : i = w := by omega
      subst heq; simp only [Vector.getElem_push_eq]
      exact Reads.add (hq.2.mono hm2) (Reads.add (Reads.const _ 1) ((haf _ (by omega)).mono (le_trans hm hm2)))

private theorem fermMul2Step_arith (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) {sum : Word w} {cout : Wire}
    (hadd : wordVal env sum + 2 ^ w * (cout.eval env).val =
      wordVal env (negRotl1 (vpop af)) + wordVal env (fermMul2Row1 w af[w])) :
    (wordVal env (sum.push (cout + ((1 : Wire) + af[w]))) : ℤ) ≡
      2 * (wordVal env af : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hpush : wordVal env (sum.push (cout + ((1 : Wire) + af[w]))) =
      wordVal env sum + 2 ^ w * ((cout + ((1 : Wire) + af[w])).eval env).val :=
    wordVal_push env sum _
  have hneg := wordVal_negRotl1 env hw (vpop af)
  have haf_pop : wordVal env af = wordVal env (vpop af) + 2 ^ w * (af[w].eval env).val := by
    rw [wordVal_pop env af]
  rcases f2_cases (af[w].eval env) with h0 | h1
  · have hr1 : wordVal env (fermMul2Row1 w af[w]) = 0 := wordVal_fermMul2Row1_zero env w h0
    rw [hr1, add_zero] at hadd
    have hlt : wordVal env (negRotl1 (vpop af)) < 2 ^ w := wordVal_lt env _
    have hcout0 : cout.eval env = 0 := by
      have hcv : (cout.eval env).val = 0 := by nlinarith
      exact (ZMod.val_eq_zero _).mp hcv
    have hbit1 : ((cout + ((1 : Wire) + af[w])).eval env) = 1 := by
      simp [Expression.eval, hcout0, h0]
    have h1v : (1 : K).val = 1 := rfl
    rw [hpush, hbit1, h1v, mul_one]
    have hsum0 : wordVal env sum = wordVal env (negRotl1 (vpop af)) := by
      rw [hcout0] at hadd; simp at hadd; exact hadd
    rw [hsum0]
    rw [h0] at haf_pop
    simp only [ZMod.val_zero, mul_zero, add_zero] at haf_pop
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    refine ⟨(((vpop af)[w - 1]'(by omega)).eval env).val - 1, ?_⟩
    zify at hneg ⊢
    rw [haf_pop]; linarith
  · have hr1 : wordVal env (fermMul2Row1 w af[w]) = 2 ^ w - 2 := wordVal_fermMul2Row1_one env hw h1
    rw [hr1] at hadd
    have hbitc : ((cout + ((1 : Wire) + af[w])).eval env) = cout.eval env := by
      simp only [Expression.eval, h1]
      have h2 : (1 : K) + 1 = 0 := by decide
      rw [h2, add_zero]
    rw [hpush, hbitc, hadd]
    have h1v : (1 : K).val = 1 := rfl
    rw [h1, h1v, mul_one] at haf_pop
    have hpow2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    rw [Int.modEq_iff_dvd, show (modVal .ferm w : ℤ) = (2 ^ w + 1 : ℤ) by simp [modVal]]
    refine ⟨1 + (((vpop af)[w - 1]'(by omega)).eval env).val, ?_⟩
    rw [haf_pop]
    zify [hpow2] at hneg ⊢
    linarith

theorem fermMul2Step_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) :
    soundJudge env (fermMul2Step af) (fun r =>
      (wordVal env r : ℤ) ≡ 2 * (wordVal env af : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (rippleAddCin_sound env (negRotl1 (vpop af)) (fermMul2Row1 w af[w]) (0 : Wire)) fun q hq =>
  soundJudge.pure _ (by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact fermMul2Step_arith env hw af hq.symm)

theorem fermMul2Step_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (af : Word (w + 1)) :
    completeJudge env (fermMul2Step af) (fun r =>
      (wordVal env.toEnvironment r : ℤ) ≡ 2 * (wordVal env.toEnvironment af : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (rippleAddCin_complete env (negRotl1 (vpop af)) (fermMul2Row1 w af[w]) (0 : Wire)) fun q hq =>
  completeJudge.pure _ (by
    simp only [Expression.eval, ZMod.val_zero, add_zero] at hq
    exact fermMul2Step_arith env.toEnvironment hw af hq.symm)

def pairMul2 : {ws : List ℕ} → AllPos ws → PairVec ws → Circuit K (PairVec ws)
  | [], _, .nil => pure .nil
  | _ :: _, hws, .cons am af ar => do
    let f ← fermMul2Step af
    let rest ← pairMul2 (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons (rotl1 am) f rest

def pairMul2Cost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => ⟨w, w⟩ + pairMul2Cost ws

def pairMul2Elab : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + pairMul2Elab ws

theorem pairMul2_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    CostIs (pairMul2 hws a) (pairMul2Cost ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | _ :: _, hws, .cons _ af ar =>
    costIs_eq
      (CostIs.bind (fermMul2Step_cost af) fun _ =>
       CostIs.bind (pairMul2_cost _ ar) fun _ => CostIs.pure _)
      (by simp [pairMul2Cost, count_add_zero])

theorem pairMul2_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws),
    ElabSpec (pairMul2 hws a) (pairMul2Elab ws)
  | [], _, .nil => ElabSpec.pure _
  | _ :: _, hws, .cons _ af ar =>
    ElabSpec.eq
      (ElabSpec.bind (fermMul2Step_elab af) fun _ =>
       ElabSpec.bind (pairMul2_elab _ ar) fun _ => ElabSpec.pure _)
      (by simp [pairMul2Elab])

theorem pairMul2_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      (aff → PairAffine a) → Checked aff (pairMul2 hws a) PairAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons am af ar, ha =>
    Checked.bind (fermMul2Step_checked af (fun h => (ha h).2.1)) fun _ hf =>
    Checked.bind (pairMul2_checked _ (fun h => (ha h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨affine_rotl1 (ha h).1, hf h, hrest h⟩

theorem pairMul2_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws},
      PairReads n a → Safe n (pairMul2 hws a) (fun m v => PairReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons am af ar, ha =>
    Safe.bind (fermMul2Step_safe af ha.2.1) fun _ hm1 f hf =>
    Safe.bind (pairMul2_safe _ (pairReads_mono hm1 ha.2.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨reads_rotl1 (fun i hi => (ha.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))),
       fun i hi => (hf i hi).mono (le_trans hm2 hm3),
       pairReads_mono hm3 hrest⟩

theorem pairMul2_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env a va → soundJudge env (pairMul2 hws a) (fun r => PairRepresents env r (2 * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    soundJudge.bind (fermMul2Step_sound env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    soundJudge.bind (pairMul2_sound env _ ha.2.2) fun rest hrest =>
    soundJudge.pure _ ⟨by
      have hrot := wordVal_carryShift_mod .mers env (hws w (List.mem_cons_self ..)) am
      simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
      exact hrot.trans (ha.1.mul_left 2),
      hf.trans (ha.2.1.mul_left 2), hrest⟩

theorem pairMul2_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ},
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairMul2 hws a) (fun r => PairRepresents env.toEnvironment r (2 * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons am af ar, va, ha =>
    completeJudge.bind (fermMul2Step_complete env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    completeJudge.bind (pairMul2_complete env _ ha.2.2) fun rest hrest =>
    completeJudge.pure _ ⟨by
      have hrot := wordVal_carryShift_mod .mers env.toEnvironment (hws w (List.mem_cons_self ..)) am
      simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hrot
      exact hrot.trans (ha.1.mul_left 2),
      hf.trans (ha.2.1.mul_left 2), hrest⟩

def fermMul2 : {ws : List ℕ} → AllPos ws → FermVec ws → Circuit K (FermVec ws)
  | [], _, .nil => pure .nil
  | _ :: _, hws, .cons af ar => do
    let f ← fermMul2Step af
    let rest ← fermMul2 (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar
    return .cons f rest

def fermMul2Cost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => ⟨w, w⟩ + fermMul2Cost ws

def fermMul2Elab : List ℕ → ℕ
  | [] => 0
  | w :: ws => w + fermMul2Elab ws

theorem fermMul2_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    CostIs (fermMul2 hws a) (fermMul2Cost ws)
  | [], _, .nil => costIs_eq (CostIs.pure _) rfl
  | _ :: _, hws, .cons af ar =>
    costIs_eq
      (CostIs.bind (fermMul2Step_cost af) fun _ =>
       CostIs.bind (fermMul2_cost _ ar) fun _ => CostIs.pure _)
      (by simp [fermMul2Cost, count_add_zero])

theorem fermMul2_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws),
    ElabSpec (fermMul2 hws a) (fermMul2Elab ws)
  | [], _, .nil => ElabSpec.pure _
  | _ :: _, hws, .cons af ar =>
    ElabSpec.eq
      (ElabSpec.bind (fermMul2Step_elab af) fun _ =>
       ElabSpec.bind (fermMul2_elab _ ar) fun _ => ElabSpec.pure _)
      (by simp [fermMul2Elab])

theorem fermMul2_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      (aff → FermAffine a) → Checked aff (fermMul2 hws a) FermAffine
  | [], _, .nil, _ => Checked.pure _ fun _ => trivial
  | _ :: _, hws, .cons af ar, ha =>
    Checked.bind (fermMul2Step_checked af (fun h => (ha h).1)) fun _ hf =>
    Checked.bind (fermMul2_checked _ (fun h => (ha h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermMul2_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws},
      FermReads n a → Safe n (fermMul2 hws a) (fun m v => FermReads m v)
  | [], _, .nil, _ => Safe.pure _ fun _ _ => trivial
  | _ :: _, hws, .cons af ar, ha =>
    Safe.bind (fermMul2Step_safe af ha.1) fun _ hm1 f hf =>
    Safe.bind (fermMul2_safe _ (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 =>
      ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermMul2_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env a va → soundJudge env (fermMul2 hws a) (fun r => FermRepresents env r (2 * va))
  | [], _, .nil, _, _ => soundJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    soundJudge.bind (fermMul2Step_sound env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    soundJudge.bind (fermMul2_sound env _ ha.2) fun rest hrest =>
    soundJudge.pure _ ⟨hf.trans (ha.1.mul_left 2), hrest⟩

theorem fermMul2_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ},
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermMul2 hws a) (fun r => FermRepresents env.toEnvironment r (2 * va))
  | [], _, .nil, _, _ => completeJudge.pure _ trivial
  | w :: _, hws, .cons af ar, va, ha =>
    completeJudge.bind (fermMul2Step_complete env (hws w (List.mem_cons_self ..)) af) fun f hf =>
    completeJudge.bind (fermMul2_complete env _ ha.2) fun rest hrest =>
    completeJudge.pure _ ⟨hf.trans (ha.1.mul_left 2), hrest⟩

def rnsMul2 (a : RnsVal) : Circuit K RnsVal := do
  let pairs ← pairMul2 pairWs_pos a.pairs
  let ferms ← fermMul2 fermWs_pos a.ferms
  return ⟨shl1Trunc a.p2, pairs, ferms⟩

def rnsMul2Cost : Count := pairMul2Cost pairWs + fermMul2Cost fermWs
def rnsMul2Elab : ℕ := pairMul2Elab pairWs + fermMul2Elab fermWs

theorem rnsMul2_cost (a : RnsVal) : CostIs (rnsMul2 a) rnsMul2Cost :=
  costIs_eq
    (CostIs.bind (pairMul2_cost pairWs_pos a.pairs) fun _ =>
     CostIs.bind (fermMul2_cost fermWs_pos a.ferms) fun _ => CostIs.pure _)
    (by simp [rnsMul2Cost, count_add_zero])

theorem rnsMul2_elab (a : RnsVal) : ElabSpec (rnsMul2 a) rnsMul2Elab :=
  ElabSpec.eq
    (ElabSpec.bind (pairMul2_elab pairWs_pos a.pairs) fun _ =>
     ElabSpec.bind (fermMul2_elab fermWs_pos a.ferms) fun _ => ElabSpec.pure _)
    (by simp [rnsMul2Elab])

theorem rnsMul2_checked {aff : Prop} {a : RnsVal} (ha : aff → RnsAffine a) :
    Checked aff (rnsMul2 a) RnsAffine :=
  Checked.bind (pairMul2_checked pairWs_pos (fun h => (ha h).2.1)) fun _ hpairs =>
  Checked.bind (fermMul2_checked fermWs_pos (fun h => (ha h).2.2)) fun _ hferms =>
  Checked.pure _ fun h => ⟨affine_shl1Trunc (ha h).1, hpairs h, hferms h⟩

theorem rnsMul2_safe {n : ℕ} {a : RnsVal} (ha : RnsReads n a) :
    Safe n (rnsMul2 a) (fun m v => RnsReads m v) :=
  Safe.bind (pairMul2_safe pairWs_pos ha.2.1) fun _ hm1 pairs hpairs =>
  Safe.bind (fermMul2_safe fermWs_pos (fermReads_mono hm1 ha.2.2)) fun _ hm2 ferms hferms =>
  Safe.pure _ fun _ hm3 =>
    ⟨reads_shl1Trunc (fun i hi => (ha.1 i hi).mono (le_trans hm1 (le_trans hm2 hm3))),
     pairReads_mono (le_trans hm2 hm3) hpairs,
     fermReads_mono hm3 hferms⟩

theorem rnsMul2_sound (env : Environment K) {a : RnsVal} {va : ℤ} (ha : RnsRepresents env a va) :
    soundJudge env (rnsMul2 a) (fun r => RnsRepresents env r (2 * va)) :=
  soundJudge.bind (pairMul2_sound env pairWs_pos ha.2.1) fun pairs hpairs =>
  soundJudge.bind (fermMul2_sound env fermWs_pos ha.2.2) fun ferms hferms =>
  soundJudge.pure _ ⟨by
    have hsh := wordVal_carryShift_mod .pow2 env pow2W_pos a.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
    exact hsh.trans (ha.1.mul_left 2),
    hpairs, hferms⟩

theorem rnsMul2_complete (env : ProverEnvironment K) {a : RnsVal} {va : ℤ}
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsMul2 a) (fun r => RnsRepresents env.toEnvironment r (2 * va)) :=
  completeJudge.bind (pairMul2_complete env pairWs_pos ha.2.1) fun pairs hpairs =>
  completeJudge.bind (fermMul2_complete env fermWs_pos ha.2.2) fun ferms hferms =>
  completeJudge.pure _ ⟨by
    have hsh := wordVal_carryShift_mod .pow2 env.toEnvironment pow2W_pos a.p2
    simp only [carryShift, csaBias, Nat.cast_zero, add_zero] at hsh
    exact hsh.trans (ha.1.mul_left 2),
    hpairs, hferms⟩


/-! ## 6. Constant Fermat Subtraction (`rnsSubConst`) -/

private theorem reads_add' {n : ℕ} {a b : Wire} (ha : Reads n a) (hb : Reads n b) :
    Reads n (a + b) :=
  fun env env' h => by simp only [Expression.eval, ha env env' h, hb env env' h]

private theorem fp2_val_cases' (x : F p2) : x.val = 0 ∨ x.val = 1 := by
  have h : x.val < 2 := x.val_lt; omega

private theorem fp2_val_le_one' (x : F p2) : x.val ≤ 1 := by
  have h : x.val < 2 := x.val_lt; omega

private theorem fp2_eq_zero_of_val' (x : F p2) (h : x.val = 0) : x = 0 := by
  apply ZMod.val_injective; simpa [ZMod.val_zero] using h

private theorem fp2_eq_one_of_val' (x : F p2) (h : x.val = 1) : x = 1 := by
  apply ZMod.val_injective; rw [h]; decide

private theorem borrow_bit_eq (r b : F p2) :
    (r + b).val + b.val = r.val + 2 * (((1 : F p2) + r) * b).val := by
  have hr : r.val = 0 ∨ r.val = 1 := fp2_val_cases' r
  have hb : b.val = 0 ∨ b.val = 1 := fp2_val_cases' b
  rcases hr with hr | hr <;> rcases hb with hb | hb
  · have h1 := fp2_eq_zero_of_val' r hr; have h2 := fp2_eq_zero_of_val' b hb; subst h1 h2; decide
  · have h1 := fp2_eq_zero_of_val' r hr; have h2 := fp2_eq_one_of_val' b hb; subst h1 h2; decide
  · have h1 := fp2_eq_one_of_val' r hr; have h2 := fp2_eq_zero_of_val' b hb; subst h1 h2; decide
  · have h1 := fp2_eq_one_of_val' r hr; have h2 := fp2_eq_one_of_val' b hb; subst h1 h2; decide

private theorem wordPrefixVal_zero (env : Environment K) {w : ℕ} (r : Word w) :
    ∑ i ∈ Finset.range 0, (if h : i < w then ((r[i]'h).eval env).val else 0) * 2 ^ i = 0 := rfl

private theorem wordVal_eq_range_sum (env : Environment K) {w : ℕ} (r : Word w) :
    wordVal env r = ∑ i ∈ Finset.range w, (if h : i < w then ((r[i]'h).eval env).val else 0) * 2 ^ i := by
  rw [wordVal_eq_sum_fin]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (if h : i < w then ((r[i]'h).eval env).val else 0) * 2 ^ i)]
  apply Finset.sum_congr rfl; intro i _
  simp [i.isLt]

/-- `subBorrowAux r k hk b` computes the low `k` bits of `r - b` with borrow-out `bout`,
satisfying `wordVal out + b = prefix_k(r) + 2^k * bout`. Cost: `⟨k, k⟩`. -/
def subBorrowAux {w : ℕ} (r : Word w) : (k : ℕ) → k ≤ w → Wire → Circuit K (Word k × Wire)
  | 0, _, b => pure (#v[], b)
  | k + 1, hk, b => do
    let (lo, bk) ← subBorrowAux r k (by omega) b
    let rk : Wire := r[k]'(by omega)
    let bk1 ← andGate ((1 : Wire) + rk) bk
    return (lo.push (rk + bk), bk1)

theorem subBorrowAux_cost {w : ℕ} (r : Word w) : ∀ (k : ℕ) (hk : k ≤ w) (b : Wire),
    CostIs (subBorrowAux r k hk b) ⟨k, k⟩
  | 0, _, _ => CostIs.pure _
  | k + 1, hk, b =>
    costIs_eq
      (CostIs.bind (subBorrowAux_cost r k (by omega) b) fun res =>
       CostIs.bind (andGate_cost ((1 : Wire) + r[k]'(by omega)) res.2) fun _ =>
       CostIs.pure _)
      (by change (⟨k, k⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) = ⟨k + 1, k + 1⟩; rfl)

theorem subBorrowAux_elab {w : ℕ} (r : Word w) : ∀ (k : ℕ) (hk : k ≤ w) (b : Wire),
    ElabSpec (subBorrowAux r k hk b) k
  | 0, _, _ => ElabSpec.pure _
  | k + 1, hk, b =>
    ElabSpec.eq
      (ElabSpec.bind (subBorrowAux_elab r k (by omega) b) fun res =>
       ElabSpec.bind (andGate_elab ((1 : Wire) + r[k]'(by omega)) res.2) fun _ =>
       ElabSpec.pure _)
      (by omega)

theorem subBorrowAux_checked {aff : Prop} {w : ℕ} (r : Word w) (hr : aff → GF2Core.AffineW r) :
    ∀ (k : ℕ) (hk : k ≤ w) (b : Wire) (hb : aff → Affine b),
      Checked aff (subBorrowAux r k hk b) (fun res => GF2Core.AffineW res.1 ∧ Affine res.2)
  | 0, _, b, hb =>
    Checked.pure (#v[], b) fun h => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), hb h⟩
  | k + 1, hk, b, hb =>
    Checked.bind (subBorrowAux_checked r hr k (by omega) b hb) fun res hres =>
    Checked.bind (andGate_checked ((1 : Wire) + r[k]'(by omega)) res.2
      (fun h => affine_add (affine_const 1) (hr h k (by omega)))
      (fun h => (hres h).2)) fun bk1 hbk1 =>
    Checked.pure (res.1.push ((r[k]'(by omega)) + res.2), bk1) fun h =>
      ⟨fun i hi => by
        by_cases hik : i < k
        · rw [Vector.getElem_push_lt hik]; exact (hres h).1 i hik
        · have heq : i = k := by omega
          subst i; rw [Vector.getElem_push_eq]; exact affine_add (hr h k (by omega)) (hres h).2,
       hbk1 h⟩

theorem subBorrowAux_safe {n w : ℕ} (r : Word w) (hr : ReadsW n r) :
    ∀ (k : ℕ) (hk : k ≤ w) (b : Wire) (hb : Reads n b),
      Safe n (subBorrowAux r k hk b) (fun m res => ReadsW m res.1 ∧ Reads m res.2)
  | 0, _, b, hb =>
    Safe.pure (#v[], b) fun _ hm => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), hb.mono hm⟩
  | k + 1, hk, b, hb =>
    Safe.bind (subBorrowAux_safe r hr k (by omega) b hb) fun _ hm1 res hres =>
    Safe.bind (andGate_safe ((1 : Wire) + r[k]'(by omega)) res.2
      (reads_add' (Reads.const _ 1) ((hr k (by omega)).mono hm1)) hres.2) fun _ hm2 bk1 hbk1 =>
    Safe.pure (res.1.push ((r[k]'(by omega)) + res.2), bk1) fun _ hm3 =>
      ⟨fun i hi => by
        by_cases hik : i < k
        · rw [Vector.getElem_push_lt hik]; exact (hres.1 i hik).mono (le_trans hm2 hm3)
        · have heq : i = k := by omega
          subst i; rw [Vector.getElem_push_eq]
          exact reads_add' ((hr k (by omega)).mono (le_trans hm1 (le_trans hm2 hm3)))
            (hres.2.mono (le_trans hm2 hm3)),
       hbk1.mono hm3⟩

private theorem subBorrow_step_eq (env : Environment K) {w k : ℕ} (hk : k < w)
    (r : Word w) (lo : Word k) (b bk bk1 : Wire)
    (hlo : wordVal env lo + (b.eval env).val =
      (∑ i ∈ Finset.range k, (if h : i < w then ((r[i]'h).eval env).val else 0) * 2 ^ i) +
        2 ^ k * (bk.eval env).val)
    (hbk1 : bk1.eval env = ((1 : F p2) + (r[k]'hk).eval env) * bk.eval env) :
    wordVal env (lo.push ((r[k]'hk) + bk)) + (b.eval env).val =
      (∑ i ∈ Finset.range (k + 1), (if h : i < w then ((r[i]'h).eval env).val else 0) * 2 ^ i) +
        2 ^ (k + 1) * (bk1.eval env).val := by
  rw [wordVal_push, Finset.sum_range_succ, pow_succ]
  simp only [hk, ↓reduceDIte, Expression.eval]
  have hbit := borrow_bit_eq ((r[k]'hk).eval env) (bk.eval env)
  rw [← hbk1] at hbit
  have hstep := congrArg (· * 2 ^ k) hbit
  simp only [add_mul, mul_assoc] at hstep
  linarith [hlo, hstep]

theorem subBorrowAux_sound (env : Environment K) {w : ℕ} (r : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w) (b : Wire),
      soundJudge env (subBorrowAux r k hk b) (fun res =>
        wordVal env res.1 + (b.eval env).val =
          (∑ i ∈ Finset.range k, (if h : i < w then ((r[i]'h).eval env).val else 0) * 2 ^ i) +
            2 ^ k * (res.2.eval env).val)
  | 0, _, b => soundJudge.pure (#v[], b) (by simp [wordVal_eq_sum_fin])
  | k + 1, hk, b =>
    soundJudge.bind (subBorrowAux_sound env r k (by omega) b) fun res hres =>
    soundJudge.bind (andGate_sound env ((1 : Wire) + r[k]'(by omega)) res.2) fun bk1 hbk1 =>
    soundJudge.pure _ (subBorrow_step_eq env (by omega) r res.1 b res.2 bk1 hres
      (by simpa [Expression.eval] using hbk1))

theorem subBorrowAux_complete (env : ProverEnvironment K) {w : ℕ} (r : Word w) :
    ∀ (k : ℕ) (hk : k ≤ w) (b : Wire),
      completeJudge env (subBorrowAux r k hk b) (fun res =>
        wordVal env.toEnvironment res.1 + (b.eval env.toEnvironment).val =
          (∑ i ∈ Finset.range k, (if h : i < w then ((r[i]'h).eval env.toEnvironment).val else 0) * 2 ^ i) +
            2 ^ k * (res.2.eval env.toEnvironment).val)
  | 0, _, b => completeJudge.pure (#v[], b) (by simp [wordVal_eq_sum_fin])
  | k + 1, hk, b =>
    completeJudge.bind (subBorrowAux_complete env r k (by omega) b) fun res hres =>
    completeJudge.bind (andGate_complete env ((1 : Wire) + r[k]'(by omega)) res.2) fun bk1 hbk1 =>
    completeJudge.pure _ (subBorrow_step_eq env.toEnvironment (by omega) r res.1 b res.2 bk1 hres
      (by simpa [Expression.eval] using hbk1))

private theorem fermSubConst_fixup (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (out r : Word w) (c1 bw : Wire)
    (hb : wordVal env out + (c1.eval env).val = wordVal env r + 2 ^ w * (bw.eval env).val) :
    (wordVal env (Vector.ofFn fun i : Fin (w + 1) =>
      if h : i.val < w then out[i.val]'h + bw else bw) : ℤ) ≡
      (wordVal env r : ℤ) - ((c1.eval env).val : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  set vout : Word (w + 1) := Vector.ofFn fun i : Fin (w + 1) =>
    if h : i.val < w then out[i.val]'h + bw else bw
  rcases fp2_val_cases' (bw.eval env) with hbw0 | hbw1
  · have hbe : bw.eval env = 0 := fp2_eq_zero_of_val' _ hbw0
    have hvout : wordVal env vout = wordVal env out := by
      rw [wordVal_eq_sum_fin, wordVal_eq_sum_fin, Fin.sum_univ_castSucc]
      have hlast : (vout[(Fin.last w).val].eval env).val * 2 ^ (Fin.last w).val = 0 := by
        simp [vout, Vector.getElem_ofFn, Expression.eval, hbe]
      have hlo : ∑ i : Fin w, (vout[(i.castSucc).val].eval env).val * 2 ^ (i.castSucc).val =
          ∑ i : Fin w, (out[i.val].eval env).val * 2 ^ i.val := by
        apply Finset.sum_congr rfl; intro i _
        simp [vout, Vector.getElem_ofFn, i.isLt, Expression.eval, hbe]
      rw [hlo, hlast, add_zero]
    rw [hvout]
    have hnat : wordVal env out + (c1.eval env).val = wordVal env r := by rw [hbw0] at hb; omega
    have heq : (wordVal env out : ℤ) = (wordVal env r : ℤ) - ((c1.eval env).val : ℤ) := by
      omega
    rw [heq]
  · have hbe : bw.eval env = 1 := fp2_eq_one_of_val' _ hbw1
    have hout_lt : wordVal env out < 2 ^ w := wordVal_lt env out
    have hc1_le : (c1.eval env).val ≤ 1 := fp2_val_le_one' (c1.eval env)
    rw [hbw1, mul_one] at hb
    have hrv0 : wordVal env r = 0 := by omega
    have hc1_1 : (c1.eval env).val = 1 := by omega
    have hout_max : wordVal env out = 2 ^ w - 1 := by omega
    have hall_one : ∀ (i : ℕ) (hi : i < w), (out[i]'hi).eval env = 1 := by
      intro i hi
      by_contra hne
      have h0 : ((out[i]'hi).eval env).val = 0 := by
        rcases fp2_val_cases' ((out[i]'hi).eval env) with h | h
        · exact h
        · exact absurd (fp2_eq_one_of_val' _ h) hne
      have hsub : wordVal env out + 2 ^ i ≤ ∑ j ∈ Finset.range w, 2 ^ j := by
        rw [wordVal_eq_range_sum]
        have hsum_le :
            ∑ j ∈ Finset.range w, (if h : j < w then ((out[j]'h).eval env).val else 0) * 2 ^ j + 2 ^ i =
            ∑ j ∈ Finset.range w, ((if h : j < w then ((out[j]'h).eval env).val else 0) * 2 ^ j + if j = i then 2 ^ i else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range w) i]
          simp [hi]
        rw [hsum_le]
        apply Finset.sum_le_sum; intro j hj
        have hjw : j < w := Finset.mem_range.mp hj
        by_cases hji : j = i
        · subst hji; simp [hi, h0]
        · simp only [hji, ↓reduceIte, add_zero, hjw, ↓reduceDIte]
          simpa [one_mul] using Nat.mul_le_mul_right (2 ^ j) (fp2_val_le_one' ((out[j]'hjw).eval env))
      have hgeom : ∀ n, ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ']; have := Nat.one_le_pow n 2 (by decide); omega
      have hgeom_w := hgeom w
      have h2pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
      omega
    have hvout : wordVal env vout = 2 ^ w := by
      rw [wordVal_eq_sum_fin, Fin.sum_univ_castSucc]
      have hlo : ∑ i : Fin w, (vout[(i.castSucc).val].eval env).val * 2 ^ (i.castSucc).val = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have h1 : (out[i.val]'i.isLt).eval env = 1 := hall_one i.val i.isLt
        simp [vout, Vector.getElem_ofFn, i.isLt, Expression.eval, h1, hbe]; decide
      have hlast : (vout[(Fin.last w).val].eval env).val * 2 ^ (Fin.last w).val = 2 ^ w := by
        have h1 : (vout[(Fin.last w).val].eval env) = 1 := by simp [vout, Vector.getElem_ofFn, hbe]
        rw [h1, show (1 : F p2).val = 1 by decide, one_mul, Fin.val_last]
      rw [hlo, hlast, zero_add]
    rw [hvout, hrv0, hc1_1, Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    simp [modVal]; ring

private theorem fermSubConst_arith (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) (c : ℕ) (hc : 1 ≤ c % (2 ^ w + 1)) :
    (wordVal env (vpop af) : ℤ) + (2 ^ w - c % (2 ^ w + 1) : ℕ) +
      (((1 : Wire) + af[w]).eval env).val - 0 ≡
      (wordVal env af : ℤ) - (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
  have hm : 0 < 2 ^ w + 1 := by positivity
  have hclt : c % (2 ^ w + 1) < 2 ^ w + 1 := Nat.mod_lt c hm
  have hcle : c % (2 ^ w + 1) ≤ 2 ^ w := by omega
  have htop : (wordVal env af : ℤ) = (wordVal env (vpop af) : ℤ) + 2 ^ w * ((af[w].eval env).val : ℤ) := by
    have := wordVal_eq_sum_fin env af
    rw [Fin.sum_univ_castSucc] at this
    have hvpop : wordVal env (vpop af) = ∑ i : Fin w, ((af[i.castSucc]).eval env).val * 2 ^ i.val := by
      rw [wordVal_eq_sum_fin]
      apply Finset.sum_congr rfl; intro i _
      simp [vpop, Vector.getElem_pop]
    exact_mod_cast (by
      rw [this, hvpop]
      simp [Fin.last]; ring)
  have hcin : ((((1 : Wire) + af[w]).eval env).val : ℤ) = 1 - ((af[w].eval env).val : ℤ) := by
    rcases fp2_val_cases' (af[w].eval env) with h0 | h1
    · have he := fp2_eq_zero_of_val' _ h0
      simp [Expression.eval, he]; decide
    · have he := fp2_eq_one_of_val' _ h1
      simp [Expression.eval, he]; decide
  have hcmod : (c % (2 ^ w + 1) : ℤ) ≡ (c : ℤ) [ZMOD (modVal .ferm w : ℤ)] := by
    rw [Int.ModEq]; simp [modVal]
  rw [sub_zero, hcin, htop]
  have hlin : (wordVal env (vpop af) : ℤ) + ((2 ^ w - c % (2 ^ w + 1) : ℕ) : ℤ) +
      (1 - ((af[w].eval env).val : ℤ)) =
      (wordVal env (vpop af) : ℤ) + 2 ^ w * ((af[w].eval env).val : ℤ) - (c % (2 ^ w + 1) : ℤ) +
        (1 - ((af[w].eval env).val : ℤ)) * ((2 ^ w : ℤ) + 1) := by
    rw [Nat.cast_sub hcle]; push_cast; ring
  have h1 : (wordVal env (vpop af) : ℤ) + ((2 ^ w - c % (2 ^ w + 1) : ℕ) : ℤ) +
      (1 - ((af[w].eval env).val : ℤ)) ≡
      (wordVal env (vpop af) : ℤ) + 2 ^ w * ((af[w].eval env).val : ℤ) - (c % (2 ^ w + 1) : ℤ)
      [ZMOD (modVal .ferm w : ℤ)] := by
    rw [hlin, Int.modEq_iff_dvd]; refine ⟨-((1 - ((af[w].eval env).val : ℤ))), ?_⟩; simp [modVal]; ring
  exact h1.trans (hcmod.neg.add_left _)

/-- Constant Fermat subtraction `af - c (mod 2^w + 1)` in `2w` gates (for `1 ≤ c % (2^w + 1)`). -/
def fermSubConst {w : ℕ} (af : Word (w + 1)) (c : ℕ) : Circuit K (Word (w + 1)) := do
  let d : ℕ := 2 ^ w - c % (2 ^ w + 1)
  let (r, c1) ← rippleAddCin (vpop af) (constWord w d) ((1 : Wire) + af[w])
  let (out, bw) ← subBorrowAux r w le_rfl c1
  pure (Vector.ofFn fun i : Fin (w + 1) =>
    if h : i.val < w then out[i.val]'h + bw else bw)

def fermSubConstCost (w : ℕ) : Count := ⟨2 * w, 2 * w⟩
def fermSubConstElab (w : ℕ) : ℕ := 2 * w

theorem fermSubConst_cost {w : ℕ} (af : Word (w + 1)) (c : ℕ) :
    CostIs (fermSubConst af c) (fermSubConstCost w) :=
  costIs_eq
    (CostIs.bind (rippleAddCin_cost _ _ _) fun rc =>
     CostIs.bind (subBorrowAux_cost rc.1 w le_rfl rc.2) fun _ => CostIs.pure _)
    (by
      unfold fermSubConstCost
      change (⟨w + (w + 0), w + (w + 0)⟩ : Count) = _
      congr 1 <;> omega)

theorem fermSubConst_elab {w : ℕ} (af : Word (w + 1)) (c : ℕ) :
    ElabSpec (fermSubConst af c) (fermSubConstElab w) :=
  ElabSpec.eq
    (ElabSpec.bind (rippleAddCin_elab _ _ _) fun rc =>
     ElabSpec.bind (subBorrowAux_elab rc.1 w le_rfl rc.2) fun _ => ElabSpec.pure _)
    (by unfold fermSubConstElab; omega)

theorem fermSubConst_checked {aff : Prop} {w : ℕ} (af : Word (w + 1)) (c : ℕ)
    (ha : aff → GF2Core.AffineW af) :
    Checked aff (fermSubConst af c) GF2Core.AffineW :=
  Checked.bind (rippleAddCin_checked _ _ _ (fun h i hi => by simpa [vpop, Vector.getElem_pop] using ha h i (Nat.lt_succ_of_lt hi)) (fun _ => affine_constWord w _)
    (fun h => affine_add (affine_const 1) (ha h w (by omega)))) fun rc hrc =>
  Checked.bind (subBorrowAux_checked rc.1 (fun h => (hrc h).1) w le_rfl rc.2 (fun h => (hrc h).2)) fun ob hob =>
  Checked.pure _ fun h i hi => by
    simp only [Vector.getElem_ofFn]
    split_ifs with hlt
    · exact affine_add ((hob h).1 i hlt) (hob h).2
    · exact (hob h).2

theorem fermSubConst_safe {n w : ℕ} (af : Word (w + 1)) (c : ℕ) (ha : ReadsW n af) :
    Safe n (fermSubConst af c) (fun m out => ReadsW m out) :=
  Safe.bind (rippleAddCin_safe _ _ _ (fun i hi => by simpa [vpop, Vector.getElem_pop] using ha i (Nat.lt_succ_of_lt hi)) (reads_constWord n w _)
    (reads_add' (Reads.const n 1) (ha w (by omega)))) fun _ hm1 rc hrc =>
  Safe.bind (subBorrowAux_safe rc.1 hrc.1 w le_rfl rc.2 hrc.2) fun _ hm2 ob hob =>
  Safe.pure _ fun _ hm3 i hi => by
    simp only [Vector.getElem_ofFn]
    split_ifs with hlt
    · exact reads_add' ((hob.1 i hlt).mono hm3) (hob.2.mono hm3)
    · exact hob.2.mono hm3

theorem fermSubConst_sound (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) (c : ℕ) (hc : 1 ≤ c % (2 ^ w + 1)) :
    soundJudge env (fermSubConst af c) (fun out =>
      (wordVal env out : ℤ) ≡ (wordVal env af : ℤ) - (c : ℤ) [ZMOD (modVal .ferm w : ℤ)]) :=
  soundJudge.bind (rippleAddCin_sound env _ _ _) fun rc hrc =>
  soundJudge.bind (subBorrowAux_sound env rc.1 w le_rfl rc.2) fun ob hob =>
  soundJudge.pure _ (by
    have hfix := fermSubConst_fixup env hw ob.1 rc.1 rc.2 ob.2 (by
      rwa [← wordVal_eq_range_sum env rc.1] at hob)
    have hclt : c % (2 ^ w + 1) < 2 ^ w + 1 := Nat.mod_lt c (by positivity)
    have hdlt : 2 ^ w - c % (2 ^ w + 1) < 2 ^ w := by omega
    have hrcZ : (wordVal env rc.1 : ℤ) - ((rc.2.eval env).val : ℤ) ≡
        (wordVal env (vpop af) : ℤ) + (2 ^ w - c % (2 ^ w + 1) : ℕ) +
          (((1 : Wire) + af[w]).eval env).val - 0 [ZMOD (modVal .ferm w : ℤ)] := by
      have hcw : wordVal env (constWord w (2 ^ w - c % (2 ^ w + 1))) = 2 ^ w - c % (2 ^ w + 1) := by
        rw [wordVal_constWord, Nat.mod_eq_of_lt hdlt]
      rw [hcw] at hrc
      have hnat : (wordVal env rc.1 : ℤ) + (2 ^ w : ℤ) * ((rc.2.eval env).val : ℤ) =
          (wordVal env (vpop af) : ℤ) + (2 ^ w - c % (2 ^ w + 1) : ℕ) +
            (((1 : Wire) + af[w]).eval env).val := by exact_mod_cast hrc.symm
      rw [Int.modEq_iff_dvd]; simp only [modVal, sub_zero]
      refine ⟨((rc.2.eval env).val : ℤ), ?_⟩
      rw [Nat.cast_sub (by omega : c % (2 ^ w + 1) ≤ 2 ^ w)] at hnat ⊢
      push_cast at hnat ⊢
      linarith
    exact hfix.trans (hrcZ.trans (fermSubConst_arith env hw af c hc)))

theorem fermSubConst_complete (env : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w)
    (af : Word (w + 1)) (c : ℕ) (hc : 1 ≤ c % (2 ^ w + 1)) :
    completeJudge env (fermSubConst af c) (fun out =>
      (wordVal env.toEnvironment out : ℤ) ≡ (wordVal env.toEnvironment af : ℤ) - (c : ℤ)
        [ZMOD (modVal .ferm w : ℤ)]) :=
  completeJudge.bind (rippleAddCin_complete env _ _ _) fun rc hrc =>
  completeJudge.bind (subBorrowAux_complete env rc.1 w le_rfl rc.2) fun ob hob =>
  completeJudge.pure _ (by
    let E := env.toEnvironment
    have hfix := fermSubConst_fixup E hw ob.1 rc.1 rc.2 ob.2 (by
      rwa [← wordVal_eq_range_sum E rc.1] at hob)
    have hclt : c % (2 ^ w + 1) < 2 ^ w + 1 := Nat.mod_lt c (by positivity)
    have hdlt : 2 ^ w - c % (2 ^ w + 1) < 2 ^ w := by omega
    have hrcZ : (wordVal E rc.1 : ℤ) - ((rc.2.eval E).val : ℤ) ≡
        (wordVal E (vpop af) : ℤ) + (2 ^ w - c % (2 ^ w + 1) : ℕ) +
          (((1 : Wire) + af[w]).eval E).val - 0 [ZMOD (modVal .ferm w : ℤ)] := by
      have hcw : wordVal E (constWord w (2 ^ w - c % (2 ^ w + 1))) = 2 ^ w - c % (2 ^ w + 1) := by
        rw [wordVal_constWord, Nat.mod_eq_of_lt hdlt]
      rw [hcw] at hrc
      have hnat : (wordVal E rc.1 : ℤ) + (2 ^ w : ℤ) * ((rc.2.eval E).val : ℤ) =
          (wordVal E (vpop af) : ℤ) + (2 ^ w - c % (2 ^ w + 1) : ℕ) +
            (((1 : Wire) + af[w]).eval E).val := by exact_mod_cast hrc.symm
      rw [Int.modEq_iff_dvd]; simp only [modVal, sub_zero]
      refine ⟨((rc.2.eval E).val : ℤ), ?_⟩
      rw [Nat.cast_sub (by omega : c % (2 ^ w + 1) ≤ 2 ^ w)] at hnat ⊢
      push_cast at hnat ⊢
      linarith
    exact hfix.trans (hrcZ.trans (fermSubConst_arith E hw af c hc)))

def pairSubConst : {ws : List ℕ} → AllPos ws → PairVec ws → ℕ → Circuit K (PairVec ws)
  | [], _, .nil, _ => pure .nil
  | w :: _, hws, .cons am af ar, c => do
    let m ← evalMersRows [am, notWord (constWord w (c % (2 ^ w - 1)))] 0
    let f ← fermSubConst af c
    let rest ← pairSubConst (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar c
    return .cons m f rest

def pairSubConstCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => evalMersRowsCost w 2 0 + fermSubConstCost w + pairSubConstCost ws

def pairSubConstElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => evalMersRowsElab w 2 0 + fermSubConstElab w + pairSubConstElab ws

theorem pairSubConst_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws) (c : ℕ),
    CostIs (pairSubConst hws a c) (pairSubConstCost ws)
  | [], _, .nil, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons am af ar, c =>
    costIs_eq
      (CostIs.bind (evalMersRows_cost [am, notWord (constWord w (c % (2 ^ w - 1)))] 0) fun _ =>
       CostIs.bind (fermSubConst_cost af c) fun _ =>
       CostIs.bind (pairSubConst_cost _ ar c) fun _ => CostIs.pure _)
      (by simp [pairSubConstCost, count_add_zero, count_add_assoc])

theorem pairSubConst_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : PairVec ws) (c : ℕ),
    ElabSpec (pairSubConst hws a c) (pairSubConstElab ws)
  | [], _, .nil, _ => ElabSpec.pure _
  | w :: ws, hws, .cons am af ar, c =>
    ElabSpec.eq
      (ElabSpec.bind (evalMersRows_elab [am, notWord (constWord w (c % (2 ^ w - 1)))] 0) fun _ =>
       ElabSpec.bind (fermSubConst_elab af c) fun _ =>
       ElabSpec.bind (pairSubConst_elab _ ar c) fun _ => ElabSpec.pure _)
      (by simp [pairSubConstElab, add_assoc])

theorem pairSubConst_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} (c : ℕ),
      (aff → PairAffine a) → Checked aff (pairSubConst hws a c) PairAffine
  | [], _, .nil, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons am af ar, c, ha =>
    Checked.bind (evalMersRows_checked [am, notWord (constWord w (c % (2 ^ w - 1)))] 0 fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (ha h).1
      · exact affine_notWord (affine_constWord w _)) fun _ hm =>
    Checked.bind (fermSubConst_checked af c (fun h => (ha h).2.1)) fun _ hf =>
    Checked.bind (pairSubConst_checked _ c (fun h => (ha h).2.2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hm h, hf h, hrest h⟩

theorem pairSubConst_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} (c : ℕ),
      PairReads n a → Safe n (pairSubConst hws a c) (fun m v => PairReads m v)
  | [], _, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons am af ar, c, ha =>
    Safe.bind (evalMersRows_safe [am, notWord (constWord w (c % (2 ^ w - 1)))] 0 fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact reads_notWord (reads_constWord n w _)) fun _ hm1 m hm =>
    Safe.bind (fermSubConst_safe af c (fun i hi => (ha.2.1 i hi).mono hm1)) fun _ hm2 f hf =>
    Safe.bind (pairSubConst_safe _ c (pairReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 rest hrest =>
    Safe.pure _ fun _ hm4 =>
      ⟨fun i hi => (hm i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
       fun i hi => (hf i hi).mono (le_trans hm3 hm4),
       pairReads_mono hm4 hrest⟩

private theorem pairSubConst_mers_step (env : Environment K) {w : ℕ} (hw : 1 ≤ w)
    {am : Word w} {va : ℤ} (c : ℕ)
    (ha : (wordVal env am : ℤ) ≡ va [ZMOD (modVal .mers w : ℤ)]) :
    listWordSum env [am, notWord (constWord w (c % (2 ^ w - 1)))] - 0 ≡
      va - (c : ℤ) [ZMOD (modVal .mers w : ℤ)] := by
  simp only [listWordSum, add_zero, sub_zero]
  have hb := constWord_mod_mers env hw c
  exact ha.add ((wordVal_notWord_mers env _).trans hb.neg)

theorem pairSubConst_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ} (c : ℕ),
      (∀ w ∈ ws, 1 ≤ c % (2 ^ w + 1)) →
      PairRepresents env a va →
      soundJudge env (pairSubConst hws a c) (fun v => PairRepresents env v (va - (c : ℤ)))
  | [], _, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, va, c, hc, ha =>
    soundJudge.bind (evalMersRows_sound env (hws w (List.mem_cons_self ..))
      [am, notWord (constWord w (c % (2 ^ w - 1)))] 0) fun _ hm =>
    soundJudge.bind (fermSubConst_sound env (hws w (List.mem_cons_self ..)) af c (hc w (List.mem_cons_self ..))) fun _ hf =>
    soundJudge.bind (pairSubConst_sound env _ c (fun u hu => hc u (List.mem_cons_of_mem _ hu)) ha.2.2) fun _ hrest =>
    soundJudge.pure _ ⟨hm.trans (pairSubConst_mers_step env (hws w (List.mem_cons_self ..)) c ha.1),
      hf.trans (ha.2.1.sub_right (c : ℤ)), hrest⟩

theorem pairSubConst_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : PairVec ws} {va : ℤ} (c : ℕ),
      (∀ w ∈ ws, 1 ≤ c % (2 ^ w + 1)) →
      PairRepresents env.toEnvironment a va →
      completeJudge env (pairSubConst hws a c) (fun v => PairRepresents env.toEnvironment v (va - (c : ℤ)))
  | [], _, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons am af ar, va, c, hc, ha =>
    completeJudge.bind (evalMersRows_complete env (hws w (List.mem_cons_self ..))
      [am, notWord (constWord w (c % (2 ^ w - 1)))] 0) fun _ hm =>
    completeJudge.bind (fermSubConst_complete env (hws w (List.mem_cons_self ..)) af c (hc w (List.mem_cons_self ..))) fun _ hf =>
    completeJudge.bind (pairSubConst_complete env _ c (fun u hu => hc u (List.mem_cons_of_mem _ hu)) ha.2.2) fun _ hrest =>
    completeJudge.pure _ ⟨hm.trans (pairSubConst_mers_step env.toEnvironment (hws w (List.mem_cons_self ..)) c ha.1),
      hf.trans (ha.2.1.sub_right (c : ℤ)), hrest⟩

def fermSubListConst : {ws : List ℕ} → AllPos ws → FermVec ws → ℕ → Circuit K (FermVec ws)
  | [], _, .nil, _ => pure .nil
  | w :: _, hws, .cons af ar, c => do
    let f ← fermSubConst af c
    let rest ← fermSubListConst (fun u hu => hws u (List.mem_cons_of_mem _ hu)) ar c
    return .cons f rest

def fermSubListConstCost : List ℕ → Count
  | [] => Count.zero
  | w :: ws => fermSubConstCost w + fermSubListConstCost ws

def fermSubListConstElab : List ℕ → ℕ
  | [] => 0
  | w :: ws => fermSubConstElab w + fermSubListConstElab ws

theorem fermSubListConst_cost : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws) (c : ℕ),
    CostIs (fermSubListConst hws a c) (fermSubListConstCost ws)
  | [], _, .nil, _ => costIs_eq (CostIs.pure _) rfl
  | w :: ws, hws, .cons af ar, c =>
    costIs_eq
      (CostIs.bind (fermSubConst_cost af c) fun _ =>
       CostIs.bind (fermSubListConst_cost _ ar c) fun _ => CostIs.pure _)
      (by simp [fermSubListConstCost, count_add_zero])

theorem fermSubListConst_elab : ∀ {ws : List ℕ} (hws : AllPos ws) (a : FermVec ws) (c : ℕ),
    ElabSpec (fermSubListConst hws a c) (fermSubListConstElab ws)
  | [], _, .nil, _ => ElabSpec.pure _
  | w :: ws, hws, .cons af ar, c =>
    ElabSpec.eq
      (ElabSpec.bind (fermSubConst_elab af c) fun _ =>
       ElabSpec.bind (fermSubListConst_elab _ ar c) fun _ => ElabSpec.pure _)
      (by simp [fermSubListConstElab])

theorem fermSubListConst_checked {aff : Prop} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} (c : ℕ),
      (aff → FermAffine a) → Checked aff (fermSubListConst hws a c) FermAffine
  | [], _, .nil, _, _ => Checked.pure _ fun _ => trivial
  | w :: ws, hws, .cons af ar, c, ha =>
    Checked.bind (fermSubConst_checked af c (fun h => (ha h).1)) fun _ hf =>
    Checked.bind (fermSubListConst_checked _ c (fun h => (ha h).2)) fun _ hrest =>
    Checked.pure _ fun h => ⟨hf h, hrest h⟩

theorem fermSubListConst_safe {n : ℕ} :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} (c : ℕ),
      FermReads n a → Safe n (fermSubListConst hws a c) (fun m v => FermReads m v)
  | [], _, .nil, _, _ => Safe.pure _ fun _ _ => trivial
  | w :: ws, hws, .cons af ar, c, ha =>
    Safe.bind (fermSubConst_safe af c ha.1) fun _ hm1 f hf =>
    Safe.bind (fermSubListConst_safe _ c (fermReads_mono hm1 ha.2)) fun _ hm2 rest hrest =>
    Safe.pure _ fun _ hm3 => ⟨fun i hi => (hf i hi).mono (le_trans hm2 hm3), fermReads_mono hm3 hrest⟩

theorem fermSubListConst_sound (env : Environment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ} (c : ℕ),
      (∀ w ∈ ws, 1 ≤ c % (2 ^ w + 1)) →
      FermRepresents env a va →
      soundJudge env (fermSubListConst hws a c) (fun v => FermRepresents env v (va - (c : ℤ)))
  | [], _, .nil, _, _, _, _ => soundJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, va, c, hc, ha =>
    soundJudge.bind (fermSubConst_sound env (hws w (List.mem_cons_self ..)) af c (hc w (List.mem_cons_self ..))) fun _ hf =>
    soundJudge.bind (fermSubListConst_sound env _ c (fun u hu => hc u (List.mem_cons_of_mem _ hu)) ha.2) fun _ hrest =>
    soundJudge.pure _ ⟨hf.trans (ha.1.sub_right (c : ℤ)), hrest⟩

theorem fermSubListConst_complete (env : ProverEnvironment K) :
    ∀ {ws : List ℕ} (hws : AllPos ws) {a : FermVec ws} {va : ℤ} (c : ℕ),
      (∀ w ∈ ws, 1 ≤ c % (2 ^ w + 1)) →
      FermRepresents env.toEnvironment a va →
      completeJudge env (fermSubListConst hws a c) (fun v => FermRepresents env.toEnvironment v (va - (c : ℤ)))
  | [], _, .nil, _, _, _, _ => completeJudge.pure _ trivial
  | w :: ws, hws, .cons af ar, va, c, hc, ha =>
    completeJudge.bind (fermSubConst_complete env (hws w (List.mem_cons_self ..)) af c (hc w (List.mem_cons_self ..))) fun _ hf =>
    completeJudge.bind (fermSubListConst_complete env _ c (fun u hu => hc u (List.mem_cons_of_mem _ hu)) ha.2) fun _ hrest =>
    completeJudge.pure _ ⟨hf.trans (ha.1.sub_right (c : ℤ)), hrest⟩

/-- Compute `a - c` in all 28 RNS moduli using `2w`-gate `fermSubConst` (`⟨847, 847⟩`). -/
def rnsSubConst (a : RnsVal) (c : ℕ) : Circuit K RnsVal := do
  let p2 ← evalPow2RowsCin (1 : Wire) [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0
  let pairs ← pairSubConst pairWs_pos a.pairs c
  let ferms ← fermSubListConst fermWs_pos a.ferms c
  return ⟨p2, pairs, ferms⟩

def rnsSubConstCost : Count :=
  evalPow2RowsCost pow2W 2 0 + pairSubConstCost pairWs + fermSubListConstCost fermWs

def rnsSubConstElab : ℕ :=
  evalPow2RowsElab pow2W 2 0 + pairSubConstElab pairWs + fermSubListConstElab fermWs

theorem rnsSubConst_cost (a : RnsVal) (c : ℕ) : CostIs (rnsSubConst a c) rnsSubConstCost :=
  costIs_eq
    (CostIs.bind (evalPow2RowsCin_cost (1 : Wire) [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0) fun _ =>
     CostIs.bind (pairSubConst_cost pairWs_pos a.pairs c) fun _ =>
     CostIs.bind (fermSubListConst_cost fermWs_pos a.ferms c) fun _ => CostIs.pure _)
    (by simp [rnsSubConstCost, count_add_zero, count_add_assoc])

theorem rnsSubConst_elab (a : RnsVal) (c : ℕ) : ElabSpec (rnsSubConst a c) rnsSubConstElab :=
  ElabSpec.eq
    (ElabSpec.bind (evalPow2RowsCin_elab (1 : Wire) [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0) fun _ =>
     ElabSpec.bind (pairSubConst_elab pairWs_pos a.pairs c) fun _ =>
     ElabSpec.bind (fermSubListConst_elab fermWs_pos a.ferms c) fun _ => ElabSpec.pure _)
    (by simp [rnsSubConstElab, add_assoc])

theorem rnsSubConst_checked {aff : Prop} {a : RnsVal} (c : ℕ) (ha : aff → RnsAffine a) :
    Checked aff (rnsSubConst a c) RnsAffine :=
  Checked.bind (evalPow2RowsCin_checked (1 : Wire) [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0
    (fun _ => affine_const 1) fun h x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (ha h).1
      · exact affine_notWord (affine_constWord pow2W _)) fun _ hp2 =>
  Checked.bind (pairSubConst_checked pairWs_pos c (fun h => (ha h).2.1)) fun _ hp =>
  Checked.bind (fermSubListConst_checked fermWs_pos c (fun h => (ha h).2.2)) fun _ hf =>
  Checked.pure _ fun h => ⟨hp2 h, hp h, hf h⟩

theorem rnsSubConst_safe {n : ℕ} {a : RnsVal} (c : ℕ) (ha : RnsReads n a) :
    Safe n (rnsSubConst a c) (fun m v => RnsReads m v) :=
  Safe.bind (evalPow2RowsCin_safe (1 : Wire) [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0
    (Reads.const n 1) fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha.1
      · exact reads_notWord (reads_constWord n pow2W _)) fun _ hm1 p2 hp2 =>
  Safe.bind (pairSubConst_safe pairWs_pos c (pairReads_mono hm1 ha.2.1)) fun _ hm2 pairs hp =>
  Safe.bind (fermSubListConst_safe fermWs_pos c (fermReads_mono (le_trans hm1 hm2) ha.2.2)) fun _ hm3 ferms hf =>
  Safe.pure _ fun _ hm4 =>
    ⟨fun i hi => (hp2 i hi).mono (le_trans hm2 (le_trans hm3 hm4)),
     pairReads_mono (le_trans hm3 hm4) hp,
     fermReads_mono hm4 hf⟩

private theorem rnsSubConst_pow2_step (env : Environment K) {a : Word pow2W} {va : ℤ} (c : ℕ)
    (ha : (wordVal env a : ℤ) ≡ va [ZMOD (modVal .pow2 pow2W : ℤ)]) :
    listWordSum env [a, notWord (constWord pow2W (c % 2 ^ pow2W))] + ((((1 : Wire).eval env).val : ℤ)) - 0 ≡
      va - (c : ℤ) [ZMOD (modVal .pow2 pow2W : ℤ)] := by
  simp only [listWordSum, add_zero, sub_zero, Expression.eval, ZMod.val_one]
  have hb := constWord_mod_pow2 env pow2W c
  have h1 := (ha.add ((wordVal_notWord_pow2 env _).trans (hb.neg.sub_right 1))).add_right 1
  rwa [show va + (-(c : ℤ) - 1) + 1 = va - (c : ℤ) by ring] at h1

theorem rnsSubConst_sound (env : Environment K) {a : RnsVal} {va : ℤ} (c : ℕ)
    (hp_pos : ∀ w ∈ pairWs, 1 ≤ c % (2 ^ w + 1))
    (hf_pos : ∀ w ∈ fermWs, 1 ≤ c % (2 ^ w + 1))
    (ha : RnsRepresents env a va) :
    soundJudge env (rnsSubConst a c) (fun v => RnsRepresents env v (va - (c : ℤ))) :=
  soundJudge.bind (evalPow2RowsCin_sound env pow2W_pos (1 : Wire)
    [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0) fun _ hp2 =>
  soundJudge.bind (pairSubConst_sound env pairWs_pos c hp_pos ha.2.1) fun _ hp =>
  soundJudge.bind (fermSubListConst_sound env fermWs_pos c hf_pos ha.2.2) fun _ hf =>
  soundJudge.pure _ ⟨hp2.trans (rnsSubConst_pow2_step env c ha.1), hp, hf⟩

theorem rnsSubConst_complete (env : ProverEnvironment K) {a : RnsVal} {va : ℤ} (c : ℕ)
    (hp_pos : ∀ w ∈ pairWs, 1 ≤ c % (2 ^ w + 1))
    (hf_pos : ∀ w ∈ fermWs, 1 ≤ c % (2 ^ w + 1))
    (ha : RnsRepresents env.toEnvironment a va) :
    completeJudge env (rnsSubConst a c) (fun v => RnsRepresents env.toEnvironment v (va - (c : ℤ))) :=
  completeJudge.bind (evalPow2RowsCin_complete env pow2W_pos (1 : Wire)
    [a.p2, notWord (constWord pow2W (c % 2 ^ pow2W))] 0) fun _ hp2 =>
  completeJudge.bind (pairSubConst_complete env pairWs_pos c hp_pos ha.2.1) fun _ hp =>
  completeJudge.bind (fermSubListConst_complete env fermWs_pos c hf_pos ha.2.2) fun _ hf =>
  completeJudge.pure _ ⟨hp2.trans (rnsSubConst_pow2_step env.toEnvironment c ha.1), hp, hf⟩

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsExtra
