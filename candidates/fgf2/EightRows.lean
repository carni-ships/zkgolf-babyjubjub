import Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows

/-! Eight rows share four nonlinear control bits. The bottom half uses
    three products to read the pair. Each coordinate's top-half difference
    needs two more products. The correction terms depend only on the low
    index, so one-hot lookup supplies them as affine expressions. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.EightRows
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup
open Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows
  (Mode Judge da db dc tab tab_reads tab_affine tab_eval)
set_option maxHeartbeats 1200000

structure Ctl (m : ℕ) where
  core : FourRows.Ctl m
  v : Wire
  rv : Wire
  sv : Wire
  tv : Wire

variable {m : ℕ}

def Ok (P : Wire → Prop) (u : Ctl m) : Prop :=
  FourRows.Ok P u.core ∧ P u.v ∧ P u.rv ∧ P u.sv ∧ P u.tv

theorem Ok.mono {k k' : ℕ} {u : Ctl m} (h : Ok (Reads k) u) (hk : k ≤ k') : Ok (Reads k') u :=
  ⟨h.1.mono hk, h.2.1.mono hk, h.2.2.1.mono hk, h.2.2.2.1.mono hk, h.2.2.2.2.mono hk⟩

def Matches (env : Environment K) (u : Ctl m) (j : ℕ) : Prop :=
  FourRows.Matches env u.core j ∧
  u.rv.eval env = u.core.r.eval env * u.v.eval env ∧
  u.sv.eval env = u.core.s.eval env * u.v.eval env ∧
  u.tv.eval env = u.core.t.eval env * u.v.eval env

def pos (env : Environment K) (u : Ctl m) (j : ℕ) : ℕ :=
  FourRows.pos env u.core j + ((m + m) + (m + m)) * (u.v.eval env).val

def delta (m : ℕ) (x : ℕ → K) (j : ℕ) := x j + x (j + ((m + m) + (m + m)))

def px (u : Ctl m) (x : ℕ → K) := u.v + tab u.core (da m (delta m x))
def py (u : Ctl m) (x : ℕ → K) := u.rv + tab u.core (delta m x)
def qx (u : Ctl m) (x : ℕ → K) := u.sv + tab u.core (dc m (delta m x))
def qy (u : Ctl m) (x : ℕ → K) := u.tv + tab u.core (db m (delta m x))
def fix (u : Ctl m) (x : ℕ → K) := tab u.core (fun j =>
  da m (delta m x) j * delta m x j + dc m (delta m x) j * db m (delta m x) j)

def extra (u : Ctl m) (x : ℕ → K) : Circuit K Wire := do
  let p ← andGate (px u x) (py u x)
  let q ← andGate (qx u x) (qy u x)
  return p + q + u.rv + u.tv + fix u x

theorem extra_cost (u : Ctl m) (x : ℕ → K) : CostIs (extra u x) ⟨2,2⟩ :=
  CostIs.bind (andGate_cost (px u x) (py u x)) fun _ =>
  CostIs.bind (andGate_cost (qx u x) (qy u x)) fun _ => CostIs.pure _

theorem extra_elab (u : Ctl m) (x : ℕ → K) : ElabSpec (extra u x) 2 :=
  ElabSpec.bind (andGate_elab (px u x) (py u x)) fun _ =>
  ElabSpec.bind (andGate_elab (qx u x) (qy u x)) fun _ => ElabSpec.pure _

theorem extra_checked {aff : Prop} (u : Ctl m) (x : ℕ → K) (h : aff → Ok Affine u) :
    Checked aff (extra u x) Affine :=
  Checked.bind (andGate_checked (px u x) (py u x)
    (fun a => affine_add (h a).2.1 (tab_affine (h a).1 _))
    (fun a => affine_add (h a).2.2.1 (tab_affine (h a).1 _))) fun _ hp =>
  Checked.bind (andGate_checked (qx u x) (qy u x)
    (fun a => affine_add (h a).2.2.2.1 (tab_affine (h a).1 _))
    (fun a => affine_add (h a).2.2.2.2 (tab_affine (h a).1 _))) fun _ hq =>
  Checked.pure _ fun a => affine_add (affine_add
    (affine_add (affine_add (hp a) (hq a)) (h a).2.2.1) (h a).2.2.2.2) (tab_affine (h a).1 _)

theorem extra_safe {k : ℕ} (u : Ctl m) (x : ℕ → K) (h : Ok (Reads k) u) :
    Safe k (extra u x) Reads :=
  Safe.bind (andGate_safe (px u x) (py u x)
    (h.2.1.add (tab_reads h.1 _)) (h.2.2.1.add (tab_reads h.1 _))) fun _ h1 _ hp =>
  Safe.bind (andGate_safe (qx u x) (qy u x)
    ((h.2.2.2.1.add (tab_reads h.1 _)).mono h1)
    ((h.2.2.2.2.add (tab_reads h.1 _)).mono h1)) fun _ h2 _ hq =>
  Safe.pure _ fun _ h3 =>
    have hu := h.mono (le_trans h1 (le_trans h2 h3))
    ((((hp.mono (le_trans h2 h3)).add (hq.mono h3)).add hu.2.2.1).add hu.2.2.2.2).add (tab_reads hu.1 _)

private theorem mix (r s v a₀ a₁ a₂ a₃ : K) :
    let b := a₀ + a₁
    let c := a₀ + a₂
    let d := b + a₂ + a₃
    let rv := r * v
    let sv := s * v
    let tv := r * s * v
    (v + b) * (rv + a₀) + (sv + d) * (tv + c) + rv + tv + (b * a₀ + d * c) =
      v * (if s = 1 then (if r = 1 then a₃ else a₂) else (if r = 1 then a₁ else a₀)) := by
  have h2 : (2 : K) = 0 := by decide
  rcases f2_cases r with rfl | rfl <;> rcases f2_cases s with rfl | rfl <;>
    rcases f2_cases v with rfl | rfl <;>
    simp only [zero_ne_one, ↓reduceIte] <;> ring_nf <;>
    simp [h2, show (4 : K) = 0 by decide]

theorem extra_spec (d : Mode) (u : Ctl m) (x : ℕ → K) {j : ℕ} (h : Matches d.view u j) :
    Judge d (extra u x) (fun w => w.eval d.view =
      u.v.eval d.view * delta m x (FourRows.pos d.view u.core j)) :=
  Judge.bind (Judge.gate d (px u x) (py u x)) fun p hp =>
  Judge.bind (Judge.gate d (qx u x) (qy u x)) fun q hq =>
  Judge.pure _ (by
    simp only [Expression.eval, hp, hq, px, py, qx, qy, fix, tab_eval h.1, h.2.1, h.2.2.1,
      h.2.2.2, h.1.2.2, da, db, dc]
    rw [mix]
    rcases f2_cases (u.core.r.eval d.view) with hr | hr <;>
      rcases f2_cases (u.core.s.eval d.view) with hs | hs <;>
      simp [FourRows.pos, hr, hs, show (1 : K).val = 1 by decide])

def cell (u : Ctl m) (x y : ℕ → K) : Circuit K (Wire × Wire) := do
  let z ← FourRows.cell u.core x y
  let dx ← extra u x
  let dy ← extra u y
  return (z.1 + dx, z.2 + dy)

theorem cell_cost (u : Ctl m) (x y : ℕ → K) : CostIs (cell u x y) ⟨7,7⟩ :=
  CostIs.bind (FourRows.cell_cost u.core x y) fun _ =>
  CostIs.bind (extra_cost u x) fun _ => CostIs.bind (extra_cost u y) fun _ => CostIs.pure _

theorem cell_elab (u : Ctl m) (x y : ℕ → K) : ElabSpec (cell u x y) 7 :=
  ElabSpec.bind (FourRows.cell_elab u.core x y) fun _ =>
  ElabSpec.bind (extra_elab u x) fun _ => ElabSpec.bind (extra_elab u y) fun _ => ElabSpec.pure _

theorem cell_checked {aff : Prop} (u : Ctl m) (x y : ℕ → K) (h : aff → Ok Affine u) :
    Checked aff (cell u x y) (fun w => Affine w.1 ∧ Affine w.2) :=
  Checked.bind (FourRows.cell_checked u.core x y (fun a => (h a).1)) fun _ hz =>
  Checked.bind (extra_checked u x h) fun _ hx =>
  Checked.bind (extra_checked u y h) fun _ hy =>
  Checked.pure _ fun a => ⟨affine_add (hz a).1 (hx a), affine_add (hz a).2 (hy a)⟩

theorem cell_safe {k : ℕ} (u : Ctl m) (x y : ℕ → K) (h : Ok (Reads k) u) :
    Safe k (cell u x y) (fun n w => Reads n w.1 ∧ Reads n w.2) :=
  Safe.bind (FourRows.cell_safe u.core x y h.1) fun _ h1 _ hz =>
  Safe.bind (extra_safe u x (h.mono h1)) fun _ h2 _ hx =>
  Safe.bind (extra_safe u y (h.mono (le_trans h1 h2))) fun _ h3 _ hy =>
  Safe.pure _ fun _ h4 =>
    have hk := le_trans h2 (le_trans h3 h4)
    ⟨(hz.1.mono hk).add (hx.mono (le_trans h3 h4)), (hz.2.mono hk).add (hy.mono h4)⟩

private theorem choose (env : Environment K) (u : Ctl m) (j : ℕ) (x : ℕ → K) :
    x (FourRows.pos env u.core j) + u.v.eval env * delta m x (FourRows.pos env u.core j) =
    x (pos env u j) := by
  rcases f2_cases (u.v.eval env) with hv | hv <;>
    simp [pos, delta, hv, show (1 : K).val = 1 by decide, ← add_assoc, f2_add_self]

theorem cell_spec (d : Mode) (u : Ctl m) (x y : ℕ → K) {j : ℕ} (h : Matches d.view u j) :
    Judge d (cell u x y) (fun w => w.1.eval d.view = x (pos d.view u j) ∧
      w.2.eval d.view = y (pos d.view u j)) :=
  Judge.bind (FourRows.cell_spec d u.core x y h.1) fun _ hz =>
  Judge.bind (extra_spec d u x h) fun _ hx =>
  Judge.bind (extra_spec d u y h) fun _ hy =>
  Judge.pure _ (by simp only [Expression.eval, hz.1, hz.2, hx, hy, choose, and_self])

def column (f : ℕ → ℕ) (i j : ℕ) : K := if (f j).testBit i then 1 else 0

def block (u : Ctl m) (x y : ℕ → ℕ) : (w : ℕ) → Circuit K (Word w × Word w)
  | 0 => pure (#v[], #v[])
  | w+1 => do
    let lo ← block u x y w
    let hi ← cell u (column x w) (column y w)
    return (lo.1.push hi.1, lo.2.push hi.2)

private theorem counts (a b : ℕ) : (⟨a,a⟩ + ⟨b,b⟩ : Count) = ⟨a+b,a+b⟩ := rfl

theorem block_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ w, CostIs (block u x y w) ⟨7*w,7*w⟩
  | 0 => CostIs.pure _
  | w+1 => costIs_eq (CostIs.bind (block_cost u x y w) fun _ =>
    CostIs.bind (cell_cost u (column x w) (column y w)) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, Nat.add_zero, Nat.mul_succ])

theorem block_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ w, ElabSpec (block u x y w) (7*w)
  | 0 => ElabSpec.pure _
  | w+1 => ElabSpec.eq (ElabSpec.bind (block_elab u x y w) fun _ =>
    ElabSpec.bind (cell_elab u (column x w) (column y w)) fun _ => ElabSpec.pure _) (by omega)

private theorem push_ok {w : ℕ} {P : Wire → Prop} {l : Word w} {h : Wire}
    (hl : ∀ i (hi : i < w), P l[i]) (hh : P h) :
    ∀ i (hi : i < w + 1), P (l.push h)[i] := by
  intro i hi
  by_cases hw : i < w
  · rw [Vector.getElem_push_lt hw]; exact hl i hw
  · have : i = w := by omega
    subst i; rw [Vector.getElem_push_eq]; exact hh

theorem block_checked {aff : Prop} (u : Ctl m) (x y : ℕ → ℕ) (hu : aff → Ok Affine u) :
    ∀ w, Checked aff (block u x y w) (fun z => GF2Core.AffineW z.1 ∧ GF2Core.AffineW z.2)
  | 0 => Checked.pure _ fun _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | w+1 =>
    Checked.bind (block_checked u x y hu w) fun _ hl =>
    Checked.bind (cell_checked u (column x w) (column y w) hu) fun _ hh =>
    Checked.pure _ fun a => ⟨push_ok (hl a).1 (hh a).1, push_ok (hl a).2 (hh a).2⟩

theorem block_safe {k : ℕ} (u : Ctl m) (x y : ℕ → ℕ) (hu : Ok (Reads k) u) :
    ∀ w, Safe k (block u x y w) (fun n z => ReadsW n z.1 ∧ ReadsW n z.2)
  | 0 => Safe.pure _ fun _ _ => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | w+1 =>
    Safe.bind (block_safe u x y hu w) fun _ h1 _ hl =>
    Safe.bind (cell_safe u (column x w) (column y w) (hu.mono h1)) fun _ h2 _ hh =>
    Safe.pure _ fun _ h3 => ⟨push_ok (hl.1.mono (le_trans h2 h3)) (hh.1.mono h3),
      push_ok (hl.2.mono (le_trans h2 h3)) (hh.2.mono h3)⟩

private theorem push_val (env : Environment K) {w : ℕ} {l : Word w} {h : Wire}
    {x : ℕ → ℕ} {j : ℕ} (hl : wordVal env l = x j % 2^w) (hh : h.eval env = column x w j) :
    wordVal env (l.push h) = x j % 2^(w+1) := by
  rw [wordVal_push, hl, hh, ← wordVal_constWord env (w+1) (x j), wordVal_pop]
  have hpop : wordVal env (constWord (w+1) (x j)).pop = wordVal env (constWord w (x j)) := by
    apply congrArg (wordVal env)
    ext i hi
    simp [constWord]
  rw [hpop, wordVal_constWord env w (x j)]
  simp only [constWord, Vector.getElem_ofFn, column, wordVal_constBit]
  split <;> simp [show (1 : K).val = 1 by decide]

theorem block_spec (d : Mode) (u : Ctl m) (x y : ℕ → ℕ) {j : ℕ} (h : Matches d.view u j) :
    ∀ w, Judge d (block u x y w) (fun z =>
      wordVal d.view z.1 = x (pos d.view u j) % 2^w ∧
      wordVal d.view z.2 = y (pos d.view u j) % 2^w)
  | 0 => Judge.pure _ (by simp [wordVal_zero_n, Nat.mod_one])
  | w+1 =>
    Judge.bind (block_spec d u x y h w) fun _ hl =>
    Judge.bind (cell_spec d u (column x w) (column y w) h) fun _ hh =>
    Judge.pure _ ⟨push_val d.view (x := x) (j := pos d.view u j) hl.1 hh.1,
      push_val d.view (x := y) (j := pos d.view u j) hl.2 hh.2⟩

-- Apply the block twice per paired modulus and once per remaining modulus.
def residue (z : ℕ) (x : ℕ → ℕ) (j : ℕ) := x j % z

def pairs (u : Ctl m) (x y : ℕ → ℕ) : (ws : List ℕ) → Circuit K (PairVec ws × PairVec ws)
  | [] => pure (.nil, .nil)
  | w :: ws => do
    let a ← block u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w
    let b ← block u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)
    let c ← pairs u x y ws
    return (.cons a.1 b.1 c.1, .cons a.2 b.2 c.2)

def ferms (u : Ctl m) (x y : ℕ → ℕ) : (ws : List ℕ) → Circuit K (FermVec ws × FermVec ws)
  | [] => pure (.nil, .nil)
  | w :: ws => do
    let b ← block u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)
    let c ← ferms u x y ws
    return (.cons b.1 c.1, .cons b.2 c.2)

def rns (u : Ctl m) (x y : ℕ → ℕ) : Circuit K (RnsVal × RnsVal) := do
  let a ← block u (residue (modVal .pow2 pow2W) x) (residue (modVal .pow2 pow2W) y) pow2W
  let b ← pairs u x y pairWs
  let c ← ferms u x y fermWs
  return (⟨a.1, b.1, c.1⟩, ⟨a.2, b.2, c.2⟩)

theorem pairs_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, CostIs (pairs u x y ws) ⟨7*pairVecBits ws,7*pairVecBits ws⟩
  | [] => CostIs.pure _
  | w :: ws => costIs_eq
    (CostIs.bind (block_cost u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w) fun _ =>
     CostIs.bind (block_cost u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     CostIs.bind (pairs_cost u x y ws) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, pairVecBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem ferms_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, CostIs (ferms u x y ws) ⟨7*fermVecBits ws,7*fermVecBits ws⟩
  | [] => CostIs.pure _
  | w :: ws => costIs_eq
    (CostIs.bind (block_cost u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     CostIs.bind (ferms_cost u x y ws) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, fermVecBits, Nat.mul_add, Nat.add_zero])

theorem rns_cost (u : Ctl m) (x y : ℕ → ℕ) :
    CostIs (rns u x y) ⟨7*muxRnsBits,7*muxRnsBits⟩ :=
  costIs_eq (CostIs.bind (block_cost u (residue (modVal .pow2 pow2W) x)
    (residue (modVal .pow2 pow2W) y) pow2W) fun _ =>
    CostIs.bind (pairs_cost u x y pairWs) fun _ =>
    CostIs.bind (ferms_cost u x y fermWs) fun _ => CostIs.pure _)
  (by simp only [Count.zero, counts, muxRnsBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem pairs_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, ElabSpec (pairs u x y ws) (7*pairVecBits ws)
  | [] => ElabSpec.pure _
  | w :: ws => ElabSpec.eq
    (ElabSpec.bind (block_elab u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w) fun _ =>
     ElabSpec.bind (block_elab u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     ElabSpec.bind (pairs_elab u x y ws) fun _ => ElabSpec.pure _)
    (by simp only [pairVecBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem ferms_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, ElabSpec (ferms u x y ws) (7*fermVecBits ws)
  | [] => ElabSpec.pure _
  | w :: ws => ElabSpec.eq
    (ElabSpec.bind (block_elab u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     ElabSpec.bind (ferms_elab u x y ws) fun _ => ElabSpec.pure _)
    (by simp only [fermVecBits, Nat.mul_add, Nat.add_zero])

theorem rns_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ElabSpec (rns u x y) (7*muxRnsBits) :=
  ElabSpec.eq (ElabSpec.bind (block_elab u (residue (modVal .pow2 pow2W) x)
    (residue (modVal .pow2 pow2W) y) pow2W) fun _ =>
    ElabSpec.bind (pairs_elab u x y pairWs) fun _ =>
    ElabSpec.bind (ferms_elab u x y fermWs) fun _ => ElabSpec.pure _)
  (by simp only [muxRnsBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem pairs_checked {aff : Prop} (u : Ctl m) (x y : ℕ → ℕ) (hu : aff → Ok Affine u) :
    ∀ ws, Checked aff (pairs u x y ws) (fun z => PairAffine z.1 ∧ PairAffine z.2)
  | [] => Checked.pure _ fun _ => ⟨trivial, trivial⟩
  | w :: ws =>
    Checked.bind (block_checked u (residue (modVal .mers w) x) (residue (modVal .mers w) y) hu w) fun _ ha =>
    Checked.bind (block_checked u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) hu (w+1)) fun _ hb =>
    Checked.bind (pairs_checked u x y hu ws) fun _ hc =>
    Checked.pure _ fun t => ⟨⟨(ha t).1, (hb t).1, (hc t).1⟩, ⟨(ha t).2, (hb t).2, (hc t).2⟩⟩

theorem ferms_checked {aff : Prop} (u : Ctl m) (x y : ℕ → ℕ) (hu : aff → Ok Affine u) :
    ∀ ws, Checked aff (ferms u x y ws) (fun z => FermAffine z.1 ∧ FermAffine z.2)
  | [] => Checked.pure _ fun _ => ⟨trivial, trivial⟩
  | w :: ws =>
    Checked.bind (block_checked u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) hu (w+1)) fun _ hb =>
    Checked.bind (ferms_checked u x y hu ws) fun _ hc =>
    Checked.pure _ fun t => ⟨⟨(hb t).1, (hc t).1⟩, ⟨(hb t).2, (hc t).2⟩⟩

theorem rns_checked {aff : Prop} (u : Ctl m) (x y : ℕ → ℕ) (hu : aff → Ok Affine u) :
    Checked aff (rns u x y) (fun z => RnsAffine z.1 ∧ RnsAffine z.2) :=
  Checked.bind (block_checked u (residue (modVal .pow2 pow2W) x) (residue (modVal .pow2 pow2W) y)
    hu pow2W) fun _ ha =>
  Checked.bind (pairs_checked u x y hu pairWs) fun _ hb =>
  Checked.bind (ferms_checked u x y hu fermWs) fun _ hc =>
  Checked.pure _ fun t => ⟨⟨(ha t).1, (hb t).1, (hc t).1⟩, ⟨(ha t).2, (hb t).2, (hc t).2⟩⟩

theorem pairs_safe (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ {k : ℕ} (ws : List ℕ), Ok (Reads k) u →
      Safe k (pairs u x y ws) (fun n z => PairReads n z.1 ∧ PairReads n z.2)
  | _, [], _ => Safe.pure _ fun _ _ => ⟨trivial, trivial⟩
  | _, w :: ws, hu =>
    Safe.bind (block_safe u (residue (modVal .mers w) x) (residue (modVal .mers w) y) hu w) fun _ h1 _ ha =>
    Safe.bind (block_safe u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y)
      (hu.mono h1) (w+1)) fun _ h2 _ hb =>
    Safe.bind (pairs_safe u x y ws (hu.mono (le_trans h1 h2))) fun _ h3 _ hc =>
    Safe.pure _ fun _ h4 =>
      have h34 := le_trans h3 h4
      ⟨⟨ha.1.mono (le_trans h2 h34), hb.1.mono h34, pairReads_mono h4 hc.1⟩,
       ⟨ha.2.mono (le_trans h2 h34), hb.2.mono h34, pairReads_mono h4 hc.2⟩⟩

theorem ferms_safe (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ {k : ℕ} (ws : List ℕ), Ok (Reads k) u →
      Safe k (ferms u x y ws) (fun n z => FermReads n z.1 ∧ FermReads n z.2)
  | _, [], _ => Safe.pure _ fun _ _ => ⟨trivial, trivial⟩
  | _, w :: ws, hu =>
    Safe.bind (block_safe u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) hu (w+1)) fun _ h1 _ hb =>
    Safe.bind (ferms_safe u x y ws (hu.mono h1)) fun _ h2 _ hc =>
    Safe.pure _ fun _ h3 =>
      ⟨⟨hb.1.mono (le_trans h2 h3), fermReads_mono h3 hc.1⟩,
       ⟨hb.2.mono (le_trans h2 h3), fermReads_mono h3 hc.2⟩⟩

theorem rns_safe {k : ℕ} (u : Ctl m) (x y : ℕ → ℕ) (hu : Ok (Reads k) u) :
    Safe k (rns u x y) (fun n z => RnsReads n z.1 ∧ RnsReads n z.2) :=
  Safe.bind (block_safe u (residue (modVal .pow2 pow2W) x)
    (residue (modVal .pow2 pow2W) y) hu pow2W) fun _ h1 _ ha =>
  Safe.bind (pairs_safe u x y pairWs (hu.mono h1)) fun _ h2 _ hb =>
  Safe.bind (ferms_safe u x y fermWs (hu.mono (le_trans h1 h2))) fun _ h3 _ hc =>
  Safe.pure _ fun _ h4 =>
    have h34 := le_trans h3 h4
    ⟨⟨ha.1.mono (le_trans h2 h34), pairReads_mono h34 hb.1, fermReads_mono h4 hc.1⟩,
     ⟨ha.2.mono (le_trans h2 h34), pairReads_mono h34 hb.2, fermReads_mono h4 hc.2⟩⟩

-- The same digit bounds as in GF2RnsLookup.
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

private theorem to_rep {v a z w : ℕ} (hv : v = a % z % 2^w) (ha : a % z < 2^w) :
    (v : ℤ) ≡ (a : ℤ) [ZMOD (z : ℤ)] := by
  rw [hv, Nat.mod_eq_of_lt ha]
  exact natCast_mod_modEq_int _ _

theorem pairs_spec (d : Mode) (u : Ctl m) (x y : ℕ → ℕ) {j : ℕ} (hu : Matches d.view u j) :
    ∀ ws, AllPos ws → Judge d (pairs u x y ws) (fun z =>
      PairRepresents d.view z.1 (x (pos d.view u j)) ∧ PairRepresents d.view z.2 (y (pos d.view u j)))
  | [], _ => Judge.pure _ ⟨trivial, trivial⟩
  | w :: ws, hw =>
    have hw' := hw w (List.mem_cons_self ..)
    Judge.bind (block_spec d u (residue (modVal .mers w) x) (residue (modVal .mers w) y) hu w) fun _ ha =>
    Judge.bind (block_spec d u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) hu (w+1)) fun _ hb =>
    Judge.bind (pairs_spec d u x y hu ws (fun v hv => hw v (List.mem_cons_of_mem w hv))) fun _ hc =>
    Judge.pure _ ⟨⟨to_rep ha.1 (mod_lt_pow2_mers _ w hw'), to_rep hb.1 (mod_lt_pow2_ferm _ w), hc.1⟩,
      ⟨to_rep ha.2 (mod_lt_pow2_mers _ w hw'), to_rep hb.2 (mod_lt_pow2_ferm _ w), hc.2⟩⟩

theorem ferms_spec (d : Mode) (u : Ctl m) (x y : ℕ → ℕ) {j : ℕ} (hu : Matches d.view u j) :
    ∀ ws, Judge d (ferms u x y ws) (fun z =>
      FermRepresents d.view z.1 (x (pos d.view u j)) ∧ FermRepresents d.view z.2 (y (pos d.view u j)))
  | [] => Judge.pure _ ⟨trivial, trivial⟩
  | w :: ws =>
    Judge.bind (block_spec d u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) hu (w+1)) fun _ hb =>
    Judge.bind (ferms_spec d u x y hu ws) fun _ hc =>
    Judge.pure _ ⟨⟨to_rep hb.1 (mod_lt_pow2_ferm _ w), hc.1⟩,
      ⟨to_rep hb.2 (mod_lt_pow2_ferm _ w), hc.2⟩⟩

theorem rns_spec (d : Mode) (u : Ctl m) (x y : ℕ → ℕ) {j : ℕ} (hu : Matches d.view u j) :
    Judge d (rns u x y) (fun z =>
      RnsRepresents d.view z.1 (x (pos d.view u j)) ∧ RnsRepresents d.view z.2 (y (pos d.view u j))) :=
  Judge.bind (block_spec d u (residue (modVal .pow2 pow2W) x) (residue (modVal .pow2 pow2W) y)
    hu pow2W) fun _ ha =>
  Judge.bind (pairs_spec d u x y hu pairWs pairWs_pos) fun _ hb =>
  Judge.bind (ferms_spec d u x y hu fermWs) fun _ hc =>
  Judge.pure _ ⟨⟨to_rep ha.1 (mod_lt_pow2_pow2 _ pow2W), hb.1, hc.1⟩,
    ⟨to_rep ha.2 (mod_lt_pow2_pow2 _ pow2W), hb.2, hc.2⟩⟩

open Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup
variable {n : ℕ}

def ctl (oh : Word (2^n)) (b : Word (n+3)) (t rv sv tv : Wire) : Ctl (2^n) :=
  ⟨⟨oh, b[n], b[n+1], t⟩, b[n+2], rv, sv, tv⟩

def dual (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ) : Circuit K (Row × Row) := do
  let t ← andGate b[n] b[n+1]
  let rv ← andGate b[n] b[n+2]
  let sv ← andGate b[n+1] b[n+2]
  let tv ← andGate t b[n+2]
  let z ← rns (ctl oh b t rv sv tv) x y
  return ((witRow oh 3 b x, z.1), (witRow oh 3 b y, z.2))

def dualCost := 4 + 7*muxRnsBits

theorem dual_cost (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ) :
    CostIs (dual oh b x y) ⟨dualCost, dualCost⟩ :=
  costIs_eq (CostIs.bind (andGate_cost b[n] b[n+1]) fun t =>
    CostIs.bind (andGate_cost b[n] b[n+2]) fun rv =>
    CostIs.bind (andGate_cost b[n+1] b[n+2]) fun sv =>
    CostIs.bind (andGate_cost t b[n+2]) fun tv =>
    CostIs.bind (rns_cost (ctl oh b t rv sv tv) x y) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, Nat.add_zero, dualCost, ← Nat.add_assoc])

theorem dual_elab (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ) :
    ElabSpec (dual oh b x y) dualCost :=
  ElabSpec.eq (ElabSpec.bind (andGate_elab b[n] b[n+1]) fun t =>
    ElabSpec.bind (andGate_elab b[n] b[n+2]) fun rv =>
    ElabSpec.bind (andGate_elab b[n+1] b[n+2]) fun sv =>
    ElabSpec.bind (andGate_elab t b[n+2]) fun tv =>
    ElabSpec.bind (rns_elab (ctl oh b t rv sv tv) x y) fun _ => ElabSpec.pure _)
    (by simp only [Nat.add_zero, dualCost, ← Nat.add_assoc])

theorem dual_checked {aff : Prop} (oh : Word (2^n)) (ho : aff → GF2Core.AffineW oh)
    (b : Word (n+3)) (x y : ℕ → ℕ) (hb : aff → GF2Core.AffineW b) :
    Checked aff (dual oh b x y) (fun z => RnsAffine z.1.2 ∧ RnsAffine z.2.2) :=
  Checked.bind (andGate_checked b[n] b[n+1] (fun a => hb a n (by omega))
    (fun a => hb a (n+1) (by omega))) fun t ht =>
  Checked.bind (andGate_checked b[n] b[n+2] (fun a => hb a n (by omega))
    (fun a => hb a (n+2) (by omega))) fun rv hr =>
  Checked.bind (andGate_checked b[n+1] b[n+2] (fun a => hb a (n+1) (by omega))
    (fun a => hb a (n+2) (by omega))) fun sv hs =>
  Checked.bind (andGate_checked t b[n+2] ht (fun a => hb a (n+2) (by omega))) fun tv hv =>
  Checked.bind (rns_checked (ctl oh b t rv sv tv) x y (fun a =>
    ⟨⟨ho a, hb a n (by omega), hb a (n+1) (by omega), ht a⟩,
      hb a (n+2) (by omega), hr a, hs a, hv a⟩)) fun _ hz =>
  Checked.pure _ hz

theorem dual_safe {k : ℕ} (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ)
    (ho : ReadsW k oh) (hb : ReadsW k b) :
    Safe k (dual oh b x y) (fun r z => (ReadsW r z.1.1 ∧ RnsReads r z.1.2) ∧
      (ReadsW r z.2.1 ∧ RnsReads r z.2.2)) :=
  Safe.bind (andGate_safe b[n] b[n+1] (hb n (by omega)) (hb (n+1) (by omega))) fun _ h1 t ht =>
  Safe.bind (andGate_safe b[n] b[n+2] ((hb n (by omega)).mono h1)
    ((hb (n+2) (by omega)).mono h1)) fun _ h2 rv hr =>
  Safe.bind (andGate_safe b[n+1] b[n+2] ((hb (n+1) (by omega)).mono (le_trans h1 h2))
    ((hb (n+2) (by omega)).mono (le_trans h1 h2))) fun _ h3 sv hs =>
  Safe.bind (andGate_safe t b[n+2] (ht.mono (le_trans h2 h3))
    ((hb (n+2) (by omega)).mono (le_trans h1 (le_trans h2 h3)))) fun _ h4 tv hv =>
    have h24 := le_trans h2 (le_trans h3 h4)
    have h14 := le_trans h1 h24
    Safe.bind (rns_safe (ctl oh b t rv sv tv) x y
      ⟨⟨ho.mono h14, (hb n (by omega)).mono h14, (hb (n+1) (by omega)).mono h14, ht.mono h24⟩,
        (hb (n+2) (by omega)).mono h14, hr.mono (le_trans h3 h4), hs.mono h4, hv⟩) fun _ h5 _ hz =>
    Safe.pure _ fun _ h6 =>
      have hk := le_trans h14 (le_trans h5 h6)
      ⟨⟨witRow_reads oh 3 b x (ho.mono hk) (hb.mono hk), rnsReads_mono h6 hz.1⟩,
        ⟨witRow_reads oh 3 b y (ho.mono hk) (hb.mono hk), rnsReads_mono h6 hz.2⟩⟩

private theorem position (env : Environment K) (oh : Word (2^n)) (b : Word (n+3)) (t r s v : Wire) :
    pos env (ctl oh b t r s v) (wordVal env (lowDigits 3 b)) = wordVal env b := by
  rw [wordVal_pop env b, wordVal_pop env b.pop, wordVal_pop env b.pop.pop]
  simp only [pos, FourRows.pos, ctl, lowDigits, vpop, pow_succ, mul_two]
  simp

theorem dual_spec (d : Mode) (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ)
    (ho : ∀ i (hi : i < 2^n), oh[i].eval d.view = if i = wordVal d.view (lowDigits 3 b) then 1 else 0) :
    Judge d (dual oh b x y) (fun z => RowSpec d.view (x (wordVal d.view b)) z.1 ∧
      RowSpec d.view (y (wordVal d.view b)) z.2) :=
  Judge.bind (Judge.gate d b[n] b[n+1]) fun t ht =>
  Judge.bind (Judge.gate d b[n] b[n+2]) fun rv hr =>
  Judge.bind (Judge.gate d b[n+1] b[n+2]) fun sv hs =>
  Judge.bind (Judge.gate d t b[n+2]) fun tv hv =>
  Judge.bind (rns_spec d (ctl oh b t rv sv tv) x y (j := wordVal d.view (lowDigits 3 b))
    ⟨⟨wordVal_lt d.view (lowDigits 3 b), ho, ht⟩, hr, hs, hv⟩) fun _ hz => by
    rw [position] at hz
    exact Judge.pure _ ⟨⟨witRow_val d.view oh 3 b x ho, hz.1⟩,
      ⟨witRow_val d.view oh 3 b y ho, hz.2⟩⟩

theorem dual_sound (env : Environment K) (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ)
    (ho : ∀ i (hi : i < 2^n), oh[i].eval env = if i = wordVal env (lowDigits 3 b) then 1 else 0) :
    soundJudge env (dual oh b x y) (fun z => RowSpec env (x (wordVal env b)) z.1 ∧
      RowSpec env (y (wordVal env b)) z.2) := dual_spec (.sound env) oh b x y ho

theorem dual_complete (env : ProverEnvironment K) (oh : Word (2^n)) (b : Word (n+3)) (x y : ℕ → ℕ)
    (ho : ∀ i (hi : i < 2^n), oh[i].eval env.toEnvironment =
      if i = wordVal env.toEnvironment (lowDigits 3 b) then 1 else 0) :
    completeJudge env (dual oh b x y) (fun z =>
      RowSpec env.toEnvironment (x (wordVal env.toEnvironment b)) z.1 ∧
      RowSpec env.toEnvironment (y (wordVal env.toEnvironment b)) z.2) :=
  dual_spec (.complete env) oh b x y ho

end Solution.BabyJubJubScalarMulFixedBaseGF2.EightRows
