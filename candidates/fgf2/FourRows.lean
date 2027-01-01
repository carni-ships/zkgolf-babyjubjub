import Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup

/-! A one-hot low part allows arbitrary functions of the low bits to be
    read as affine expressions. For two output bits we need six mixed
    coefficients on the high monomials r, s, r*s. Three products suffice.
    Their low-only terms are folded into the constant tables. -/
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup
set_option maxHeartbeats 1200000

structure Ctl (m : ℕ) where
  oh : Word m
  r : Wire
  s : Wire
  t : Wire

variable {m : ℕ}

def Ok (P : Wire → Prop) (u : Ctl m) : Prop :=
  (∀ i (hi : i < m), P u.oh[i]) ∧ P u.r ∧ P u.s ∧ P u.t

theorem Ok.mono {k k' : ℕ} {u : Ctl m} (h : Ok (Reads k) u) (hk : k ≤ k') : Ok (Reads k') u :=
  ⟨fun i hi => (h.1 i hi).mono hk, h.2.1.mono hk, h.2.2.1.mono hk, h.2.2.2.mono hk⟩

def Matches (env : Environment K) (u : Ctl m) (j : ℕ) : Prop :=
  j < m ∧ (∀ i (hi : i < m), u.oh[i].eval env = if i = j then 1 else 0) ∧
  u.t.eval env = u.r.eval env * u.s.eval env

def pos (env : Environment K) (u : Ctl m) (j : ℕ) : ℕ :=
  j + m * (u.r.eval env).val + (m + m) * (u.s.eval env).val

def tab (u : Ctl m) (f : ℕ → K) : Wire :=
  (selectConstTable 1 u.oh (fun i => (f i.val).val))[0]

theorem tab_affine {u : Ctl m} (h : Ok Affine u) (f : ℕ → K) : Affine (tab u f) :=
  affine_selectConstTable 1 h.1 (fun i => (f i.val).val) 0 (by decide)

theorem tab_reads {k : ℕ} {u : Ctl m} (h : Ok (Reads k) u) (f : ℕ → K) :
    Reads k (tab u f) :=
  reads_selectConstTable 1 h.1 (fun i => (f i.val).val) 0 (by decide)

theorem tab_eval {env : Environment K} {u : Ctl m} {j : ℕ} (h : Matches env u j) (f : ℕ → K) :
    (tab u f).eval env = f j := by
  have ht := wordVal_selectConstTable env 1 u.oh (fun i => (f i.val).val) j h.1 h.2.1
  rw [wordVal_pop, wordVal_zero_n, pow_zero, one_mul, zero_add] at ht
  exact (ZMod.val_injective 2) (ht.trans (Nat.mod_eq_of_lt (f2_val_lt (f j))))

private theorem mix (r s x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : K) :
    let a := x₀ + x₁
    let b := x₀ + x₂
    let c := a + x₂ + x₃
    let d := y₀ + y₁
    let e := y₀ + y₂
    let f := d + y₂ + y₃
    let t := r * s
    let p := (r + (b + e)) * (s + a)
    let q := (r + (f + c)) * (t + d)
    let z := (s + c) * (t + e)
    p + z + (x₀ + (b + e) * a + c * e) =
      (if s = 1 then (if r = 1 then x₃ else x₂) else (if r = 1 then x₁ else x₀)) ∧
    q + z + (y₀ + (f + c) * d + c * e) =
      (if s = 1 then (if r = 1 then y₃ else y₂) else (if r = 1 then y₁ else y₀)) := by
  have h2 : (2 : K) = 0 := by decide
  rcases f2_cases r with rfl | rfl <;> rcases f2_cases s with rfl | rfl <;>
    simp only [zero_ne_one, ↓reduceIte] <;> constructor <;> ring_nf <;>
    simp only [h2, mul_zero, zero_add, add_zero, show (4 : K) = 0 by decide]

def da (m : ℕ) (x : ℕ → K) (j : ℕ) := x j + x (j + m)
def db (m : ℕ) (x : ℕ → K) (j : ℕ) := x j + x (j + (m + m))
def dc (m : ℕ) (x : ℕ → K) (j : ℕ) := da m x j + x (j + (m + m)) + x (j + m + (m + m))

def px (u : Ctl m) (x y : ℕ → K) := u.r + tab u (fun j => db m x j + db m y j)
def py (u : Ctl m) (x : ℕ → K) := u.s + tab u (da m x)
def qx (u : Ctl m) (x y : ℕ → K) := u.r + tab u (fun j => dc m y j + dc m x j)
def qy (u : Ctl m) (y : ℕ → K) := u.t + tab u (da m y)
def zx (u : Ctl m) (x : ℕ → K) := u.s + tab u (dc m x)
def zy (u : Ctl m) (y : ℕ → K) := u.t + tab u (db m y)
def fixX (u : Ctl m) (x y : ℕ → K) := tab u (fun j =>
  x j + (db m x j + db m y j) * da m x j + dc m x j * db m y j)
def fixY (u : Ctl m) (x y : ℕ → K) := tab u (fun j =>
  y j + (dc m y j + dc m x j) * da m y j + dc m x j * db m y j)

def cell (u : Ctl m) (x y : ℕ → K) : Circuit K (Wire × Wire) := do
  let p ← andGate (px u x y) (py u x)
  let q ← andGate (qx u x y) (qy u y)
  let z ← andGate (zx u x) (zy u y)
  return (p + z + fixX u x y, q + z + fixY u x y)

theorem cell_cost (u : Ctl m) (x y : ℕ → K) : CostIs (cell u x y) ⟨3,3⟩ :=
  CostIs.bind (andGate_cost (px u x y) (py u x)) fun _ =>
  CostIs.bind (andGate_cost (qx u x y) (qy u y)) fun _ =>
  CostIs.bind (andGate_cost (zx u x) (zy u y)) fun _ => CostIs.pure _

theorem cell_elab (u : Ctl m) (x y : ℕ → K) : ElabSpec (cell u x y) 3 :=
  ElabSpec.bind (andGate_elab (px u x y) (py u x)) fun _ =>
  ElabSpec.bind (andGate_elab (qx u x y) (qy u y)) fun _ =>
  ElabSpec.bind (andGate_elab (zx u x) (zy u y)) fun _ => ElabSpec.pure _

theorem cell_checked {aff : Prop} (u : Ctl m) (x y : ℕ → K) (h : aff → Ok Affine u) :
    Checked aff (cell u x y) (fun w => Affine w.1 ∧ Affine w.2) :=
  Checked.bind (andGate_checked (px u x y) (py u x)
    (fun a => affine_add (h a).2.1 (tab_affine (h a) _))
    (fun a => affine_add (h a).2.2.1 (tab_affine (h a) _))) fun _ hp =>
  Checked.bind (andGate_checked (qx u x y) (qy u y)
    (fun a => affine_add (h a).2.1 (tab_affine (h a) _))
    (fun a => affine_add (h a).2.2.2 (tab_affine (h a) _))) fun _ hq =>
  Checked.bind (andGate_checked (zx u x) (zy u y)
    (fun a => affine_add (h a).2.2.1 (tab_affine (h a) _))
    (fun a => affine_add (h a).2.2.2 (tab_affine (h a) _))) fun _ hz =>
  Checked.pure _ fun a => ⟨affine_add (affine_add (hp a) (hz a)) (tab_affine (h a) _),
    affine_add (affine_add (hq a) (hz a)) (tab_affine (h a) _)⟩

theorem cell_safe {k : ℕ} (u : Ctl m) (x y : ℕ → K) (h : Ok (Reads k) u) :
    Safe k (cell u x y) (fun n w => Reads n w.1 ∧ Reads n w.2) :=
  Safe.bind (andGate_safe (px u x y) (py u x)
    (h.2.1.add (tab_reads h _)) (h.2.2.1.add (tab_reads h _))) fun _ h1 _ hp =>
  Safe.bind (andGate_safe (qx u x y) (qy u y)
    ((h.2.1.add (tab_reads h _)).mono h1) ((h.2.2.2.add (tab_reads h _)).mono h1)) fun _ h2 _ hq =>
  Safe.bind (andGate_safe (zx u x) (zy u y)
    ((h.2.2.1.add (tab_reads h _)).mono (le_trans h1 h2))
    ((h.2.2.2.add (tab_reads h _)).mono (le_trans h1 h2))) fun _ h3 _ hz =>
  Safe.pure _ fun _ h4 =>
    have hu := h.mono (le_trans h1 (le_trans h2 (le_trans h3 h4)))
    ⟨((hp.mono (le_trans h2 (le_trans h3 h4))).add (hz.mono h4)).add (tab_reads hu _),
      ((hq.mono (le_trans h3 h4)).add (hz.mono h4)).add (tab_reads hu _)⟩

-- Both directions use exactly the same equations for the three and-gates.
inductive Mode where
  | sound (env : Environment K)
  | complete (env : ProverEnvironment K)

def Mode.view : Mode → Environment K
  | .sound e => e
  | .complete e => e.toEnvironment

variable {α β : Type}

def Judge : Mode → Circuit K α → (α → Prop) → Prop
  | .sound e => soundJudge e
  | .complete e => completeJudge e

theorem Judge.pure {d : Mode} (a : α) {p : α → Prop} (h : p a) : Judge d (pure a) p := by
  cases d
  · exact soundJudge.pure a h
  · exact completeJudge.pure a h

theorem Judge.bind {d : Mode} {c : Circuit K α} {f : α → Circuit K β}
    {p : α → Prop} {q : β → Prop} (hc : Judge d c p) (hf : ∀ a, p a → Judge d (f a) q) :
    Judge d (c >>= f) q := by
  cases d
  · exact soundJudge.bind hc hf
  · exact completeJudge.bind hc hf

theorem Judge.gate (d : Mode) (a b : Wire) :
    Judge d (andGate a b) (fun w => w.eval d.view = a.eval d.view * b.eval d.view) := by
  cases d with
  | sound e => exact andGate_sound e _ _
  | complete e => exact andGate_complete e _ _

private theorem select_pos (env : Environment K) (u : Ctl m) (j : ℕ) (x : ℕ → K) :
    x (pos env u j) = if u.s.eval env = 1 then
      (if u.r.eval env = 1 then x (j + m + (m + m)) else x (j + (m + m)))
    else (if u.r.eval env = 1 then x (j + m) else x j) := by
  rcases f2_cases (u.r.eval env) with hr | hr <;>
    rcases f2_cases (u.s.eval env) with hs | hs <;> simp [pos, hr, hs, show (1 : K).val = 1 by decide]

theorem cell_spec (d : Mode) (u : Ctl m) (x y : ℕ → K) {j : ℕ} (h : Matches d.view u j) :
    Judge d (cell u x y) (fun w => w.1.eval d.view = x (pos d.view u j) ∧
      w.2.eval d.view = y (pos d.view u j)) :=
  Judge.bind (Judge.gate d (px u x y) (py u x)) fun p hp =>
  Judge.bind (Judge.gate d (qx u x y) (qy u y)) fun q hq =>
  Judge.bind (Judge.gate d (zx u x) (zy u y)) fun z hz =>
  Judge.pure _ (by
    simp only [Expression.eval, hp, hq, hz, px, py, qx, qy, zx, zy, fixX, fixY,
      tab_eval h, h.2.2, select_pos d.view u j]
    exact mix _ _ (x j) (x (j + m)) (x (j + (m+m))) (x (j + m + (m+m)))
      (y j) (y (j + m)) (y (j + (m+m))) (y (j + m + (m+m))))

def column (f : ℕ → ℕ) (i j : ℕ) : K := if (f j).testBit i then 1 else 0

def block (u : Ctl m) (x y : ℕ → ℕ) : (w : ℕ) → Circuit K (Word w × Word w)
  | 0 => pure (#v[], #v[])
  | w+1 => do
    let lo ← block u x y w
    let hi ← cell u (column x w) (column y w)
    return (lo.1.push hi.1, lo.2.push hi.2)

private theorem counts (a b : ℕ) : (⟨a,a⟩ + ⟨b,b⟩ : Count) = ⟨a+b,a+b⟩ := rfl

theorem block_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ w, CostIs (block u x y w) ⟨3*w,3*w⟩
  | 0 => CostIs.pure _
  | w+1 => costIs_eq (CostIs.bind (block_cost u x y w) fun _ =>
    CostIs.bind (cell_cost u (column x w) (column y w)) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, Nat.add_zero, Nat.mul_succ])

theorem block_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ w, ElabSpec (block u x y w) (3*w)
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
    ∀ ws, CostIs (pairs u x y ws) ⟨3*pairVecBits ws,3*pairVecBits ws⟩
  | [] => CostIs.pure _
  | w :: ws => costIs_eq
    (CostIs.bind (block_cost u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w) fun _ =>
     CostIs.bind (block_cost u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     CostIs.bind (pairs_cost u x y ws) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, pairVecBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem ferms_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, CostIs (ferms u x y ws) ⟨3*fermVecBits ws,3*fermVecBits ws⟩
  | [] => CostIs.pure _
  | w :: ws => costIs_eq
    (CostIs.bind (block_cost u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     CostIs.bind (ferms_cost u x y ws) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, fermVecBits, Nat.mul_add, Nat.add_zero])

theorem rns_cost (u : Ctl m) (x y : ℕ → ℕ) :
    CostIs (rns u x y) ⟨3*muxRnsBits,3*muxRnsBits⟩ :=
  costIs_eq (CostIs.bind (block_cost u (residue (modVal .pow2 pow2W) x)
    (residue (modVal .pow2 pow2W) y) pow2W) fun _ =>
    CostIs.bind (pairs_cost u x y pairWs) fun _ =>
    CostIs.bind (ferms_cost u x y fermWs) fun _ => CostIs.pure _)
  (by simp only [Count.zero, counts, muxRnsBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem pairs_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, ElabSpec (pairs u x y ws) (3*pairVecBits ws)
  | [] => ElabSpec.pure _
  | w :: ws => ElabSpec.eq
    (ElabSpec.bind (block_elab u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w) fun _ =>
     ElabSpec.bind (block_elab u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     ElabSpec.bind (pairs_elab u x y ws) fun _ => ElabSpec.pure _)
    (by simp only [pairVecBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem ferms_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, ElabSpec (ferms u x y ws) (3*fermVecBits ws)
  | [] => ElabSpec.pure _
  | w :: ws => ElabSpec.eq
    (ElabSpec.bind (block_elab u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     ElabSpec.bind (ferms_elab u x y ws) fun _ => ElabSpec.pure _)
    (by simp only [fermVecBits, Nat.mul_add, Nat.add_zero])

theorem rns_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ElabSpec (rns u x y) (3*muxRnsBits) :=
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

def ctl (oh : Word (2^n)) (b : Word (n+2)) (t : Wire) : Ctl (2^n) :=
  ⟨oh, b[n], b[n+1], t⟩

def dual (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ) : Circuit K (Row × Row) := do
  let t ← andGate b[n] b[n+1]
  let z ← rns (ctl oh b t) x y
  return ((witRow oh 2 b x, z.1), (witRow oh 2 b y, z.2))

def dualCost := 1 + 3*muxRnsBits

theorem dual_cost (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ) :
    CostIs (dual oh b x y) ⟨dualCost, dualCost⟩ :=
  costIs_eq (CostIs.bind (andGate_cost b[n] b[n+1]) fun t =>
    CostIs.bind (rns_cost (ctl oh b t) x y) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, Nat.add_zero, dualCost])

theorem dual_elab (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ) :
    ElabSpec (dual oh b x y) dualCost :=
  ElabSpec.eq (ElabSpec.bind (andGate_elab b[n] b[n+1]) fun t =>
    ElabSpec.bind (rns_elab (ctl oh b t) x y) fun _ => ElabSpec.pure _)
    (by simp only [Nat.add_zero, dualCost])

theorem dual_checked {aff : Prop} (oh : Word (2^n)) (ho : aff → GF2Core.AffineW oh)
    (b : Word (n+2)) (x y : ℕ → ℕ) (hb : aff → GF2Core.AffineW b) :
    Checked aff (dual oh b x y) (fun z => RnsAffine z.1.2 ∧ RnsAffine z.2.2) :=
  Checked.bind (andGate_checked b[n] b[n+1] (fun a => hb a n (by omega))
    (fun a => hb a (n+1) (by omega))) fun t ht =>
  Checked.bind (rns_checked (ctl oh b t) x y (fun a =>
    ⟨ho a, hb a n (by omega), hb a (n+1) (by omega), ht a⟩)) fun _ hz =>
  Checked.pure _ hz

theorem dual_safe {k : ℕ} (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ)
    (ho : ReadsW k oh) (hb : ReadsW k b) :
    Safe k (dual oh b x y) (fun r z => (ReadsW r z.1.1 ∧ RnsReads r z.1.2) ∧
      (ReadsW r z.2.1 ∧ RnsReads r z.2.2)) :=
  Safe.bind (andGate_safe b[n] b[n+1] (hb n (by omega)) (hb (n+1) (by omega))) fun _ h1 t ht =>
  Safe.bind (rns_safe (ctl oh b t) x y
    ⟨ho.mono h1, (hb n (by omega)).mono h1, (hb (n+1) (by omega)).mono h1, ht⟩) fun _ h2 _ hz =>
  Safe.pure _ fun _ h3 =>
    have hk := le_trans h1 (le_trans h2 h3)
    ⟨⟨witRow_reads oh 2 b x (ho.mono hk) (hb.mono hk), rnsReads_mono h3 hz.1⟩,
      ⟨witRow_reads oh 2 b y (ho.mono hk) (hb.mono hk), rnsReads_mono h3 hz.2⟩⟩

private theorem position (env : Environment K) (oh : Word (2^n)) (b : Word (n+2)) (t : Wire) :
    pos env (ctl oh b t) (wordVal env (lowDigits 2 b)) = wordVal env b := by
  rw [wordVal_pop env b, wordVal_pop env b.pop, pow_succ, mul_two]
  have hb : (vpop b)[n] = b[n] := by simp [vpop]
  simp only [pos, ctl, lowDigits, vpop]
  rw [show b[n] = (vpop b)[n] from hb.symm]

theorem dual_spec (d : Mode) (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ)
    (ho : ∀ i (hi : i < 2^n), oh[i].eval d.view = if i = wordVal d.view (lowDigits 2 b) then 1 else 0) :
    Judge d (dual oh b x y) (fun z => RowSpec d.view (x (wordVal d.view b)) z.1 ∧
      RowSpec d.view (y (wordVal d.view b)) z.2) :=
  Judge.bind (Judge.gate d b[n] b[n+1]) fun t ht =>
  Judge.bind (rns_spec d (ctl oh b t) x y (j := wordVal d.view (lowDigits 2 b))
    ⟨wordVal_lt d.view (lowDigits 2 b), ho, ht⟩) fun _ hz => by
    rw [position] at hz
    exact Judge.pure _ ⟨⟨witRow_val d.view oh 2 b x ho, hz.1⟩,
      ⟨witRow_val d.view oh 2 b y ho, hz.2⟩⟩

theorem dual_sound (env : Environment K) (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ)
    (ho : ∀ i (hi : i < 2^n), oh[i].eval env = if i = wordVal env (lowDigits 2 b) then 1 else 0) :
    soundJudge env (dual oh b x y) (fun z => RowSpec env (x (wordVal env b)) z.1 ∧
      RowSpec env (y (wordVal env b)) z.2) := dual_spec (.sound env) oh b x y ho

theorem dual_complete (env : ProverEnvironment K) (oh : Word (2^n)) (b : Word (n+2)) (x y : ℕ → ℕ)
    (ho : ∀ i (hi : i < 2^n), oh[i].eval env.toEnvironment =
      if i = wordVal env.toEnvironment (lowDigits 2 b) then 1 else 0) :
    completeJudge env (dual oh b x y) (fun z =>
      RowSpec env.toEnvironment (x (wordVal env.toEnvironment b)) z.1 ∧
      RowSpec env.toEnvironment (y (wordVal env.toEnvironment b)) z.2) :=
  dual_spec (.complete env) oh b x y ho

end Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows
