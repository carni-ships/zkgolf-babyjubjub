import Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows
import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Window18Opt
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.MixedRows
open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows (Mode Judge)
set_option maxHeartbeats 1200000
structure Ctl (m : ℕ) where
  oh : Word m
  rows : Word 11
variable {m : ℕ}
def Ok (P : Wire → Prop) (u : Ctl m) : Prop :=
  (∀ i (hi : i < m), P u.oh[i]) ∧ (∀ i (hi : i < 11), P u.rows[i])
theorem Ok.mono {k k' : ℕ} {u : Ctl m} (h : Ok (Reads k) u) (hk : k ≤ k') : Ok (Reads k') u :=
  ⟨fun i hi => (h.1 i hi).mono hk, fun i hi => (h.2 i hi).mono hk⟩
def Matches (env : Environment K) (u : Ctl m) (j : ℕ) : Prop :=
  j < 11*m ∧ (∀ i (hi : i < m), u.oh[i].eval env = if i = j % m then 1 else 0) ∧
  (∀ i (hi : i < 11), u.rows[i].eval env = if i = j / m then 1 else 0)
def pos (_env : Environment K) (_u : Ctl m) (j : ℕ) : ℕ := j
def tab (u : Ctl m) (f : ℕ → K) : Wire :=
  (selectConstTable 1 u.oh (fun i => (f i.val).val))[0]
theorem tab_affine {u : Ctl m} (h : Ok Affine u) (f : ℕ → K) : Affine (tab u f) :=
  affine_selectConstTable 1 h.1 (fun i => (f i.val).val) 0 (by decide)
theorem tab_reads {k : ℕ} {u : Ctl m} (h : Ok (Reads k) u) (f : ℕ → K) : Reads k (tab u f) :=
  reads_selectConstTable 1 h.1 (fun i => (f i.val).val) 0 (by decide)
theorem tab_eval {env : Environment K} {u : Ctl m} {j : ℕ} (h : Matches env u j) (f : ℕ → K) :
    (tab u f).eval env = f (j % m) := by
  have hm : 0 < m := by rcases h with ⟨hj, _, _⟩; omega
  have ht := wordVal_selectConstTable env 1 u.oh (fun i => (f i.val).val) (j % m) (Nat.mod_lt _ hm) h.2.1
  rw [wordVal_pop, wordVal_zero_n, pow_zero, one_mul, zero_add] at ht
  exact (ZMod.val_injective 2) (ht.trans (Nat.mod_eq_of_lt (f2_val_lt _)))
def delta (m : ℕ) (x : ℕ → K) (i k : ℕ) := x k + x (k+i*m)
def lhs (u : Ctl m) (x : ℕ → K) (i j : ℕ) (hi : i < 11) := u.rows[i] + tab u (delta m x j)
def rhs (u : Ctl m) (x : ℕ → K) (i j : ℕ) (hj : j < 11) := u.rows[j] + tab u (delta m x i)
def fix (u : Ctl m) (x : ℕ → K) := tab u (fun k => x k +
  delta m x 1 k * delta m x 2 k +
  delta m x 3 k * delta m x 4 k +
  delta m x 5 k * delta m x 6 k +
  delta m x 7 k * delta m x 8 k +
  delta m x 9 k * delta m x 10 k)
def cell (u : Ctl m) (x y : ℕ → K) : Circuit K (Wire × Wire) := do
  let g0 ← andGate (lhs u x 1 2 (by decide)) (rhs u x 1 2 (by decide))
  let g1 ← andGate (lhs u x 3 4 (by decide)) (rhs u x 3 4 (by decide))
  let g2 ← andGate (lhs u x 5 6 (by decide)) (rhs u x 5 6 (by decide))
  let g3 ← andGate (lhs u x 7 8 (by decide)) (rhs u x 7 8 (by decide))
  let g4 ← andGate (lhs u x 9 10 (by decide)) (rhs u x 9 10 (by decide))
  let g5 ← andGate (lhs u y 1 2 (by decide)) (rhs u y 1 2 (by decide))
  let g6 ← andGate (lhs u y 3 4 (by decide)) (rhs u y 3 4 (by decide))
  let g7 ← andGate (lhs u y 5 6 (by decide)) (rhs u y 5 6 (by decide))
  let g8 ← andGate (lhs u y 7 8 (by decide)) (rhs u y 7 8 (by decide))
  let g9 ← andGate (lhs u y 9 10 (by decide)) (rhs u y 9 10 (by decide))
  return (g0 + g1 + g2 + g3 + g4 + fix u x, g5 + g6 + g7 + g8 + g9 + fix u y)
theorem cell_cost (u : Ctl m) (x y : ℕ → K) : CostIs (cell u x y) ⟨10,10⟩ :=
  CostIs.bind (andGate_cost (lhs u x 1 2 (by decide)) (rhs u x 1 2 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u x 3 4 (by decide)) (rhs u x 3 4 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u x 5 6 (by decide)) (rhs u x 5 6 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u x 7 8 (by decide)) (rhs u x 7 8 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u x 9 10 (by decide)) (rhs u x 9 10 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u y 1 2 (by decide)) (rhs u y 1 2 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u y 3 4 (by decide)) (rhs u y 3 4 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u y 5 6 (by decide)) (rhs u y 5 6 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u y 7 8 (by decide)) (rhs u y 7 8 (by decide))) fun _ =>
  CostIs.bind (andGate_cost (lhs u y 9 10 (by decide)) (rhs u y 9 10 (by decide))) fun _ =>
  CostIs.pure _
theorem cell_elab (u : Ctl m) (x y : ℕ → K) : ElabSpec (cell u x y) 10 :=
  ElabSpec.bind (andGate_elab (lhs u x 1 2 (by decide)) (rhs u x 1 2 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u x 3 4 (by decide)) (rhs u x 3 4 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u x 5 6 (by decide)) (rhs u x 5 6 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u x 7 8 (by decide)) (rhs u x 7 8 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u x 9 10 (by decide)) (rhs u x 9 10 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u y 1 2 (by decide)) (rhs u y 1 2 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u y 3 4 (by decide)) (rhs u y 3 4 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u y 5 6 (by decide)) (rhs u y 5 6 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u y 7 8 (by decide)) (rhs u y 7 8 (by decide))) fun _ =>
  ElabSpec.bind (andGate_elab (lhs u y 9 10 (by decide)) (rhs u y 9 10 (by decide))) fun _ =>
  ElabSpec.pure _
theorem cell_checked {aff : Prop} (u : Ctl m) (x y : ℕ → K) (h : aff → Ok Affine u) :
    Checked aff (cell u x y) (fun w => Affine w.1 ∧ Affine w.2) :=
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 1 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 2 (by decide)) (tab_affine (h a) _))) fun _ hg0 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 3 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 4 (by decide)) (tab_affine (h a) _))) fun _ hg1 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 5 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 6 (by decide)) (tab_affine (h a) _))) fun _ hg2 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 7 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 8 (by decide)) (tab_affine (h a) _))) fun _ hg3 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 9 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 10 (by decide)) (tab_affine (h a) _))) fun _ hg4 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 1 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 2 (by decide)) (tab_affine (h a) _))) fun _ hg5 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 3 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 4 (by decide)) (tab_affine (h a) _))) fun _ hg6 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 5 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 6 (by decide)) (tab_affine (h a) _))) fun _ hg7 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 7 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 8 (by decide)) (tab_affine (h a) _))) fun _ hg8 =>
  Checked.bind (andGate_checked _ _ (fun a => affine_add ((h a).2 9 (by decide)) (tab_affine (h a) _)) (fun a => affine_add ((h a).2 10 (by decide)) (tab_affine (h a) _))) fun _ hg9 =>
  Checked.pure _ fun a => ⟨affine_add (affine_add (affine_add (affine_add (affine_add (hg0 a) (hg1 a)) (hg2 a)) (hg3 a)) (hg4 a)) (tab_affine (h a) _), affine_add (affine_add (affine_add (affine_add (affine_add (hg5 a) (hg6 a)) (hg7 a)) (hg8 a)) (hg9 a)) (tab_affine (h a) _)⟩
theorem cell_safe {k : ℕ} (u : Ctl m) (x y : ℕ → K) (h : Ok (Reads k) u) :
    Safe k (cell u x y) (fun n w => Reads n w.1 ∧ Reads n w.2) := by
  unfold cell
  apply Safe.bind (andGate_safe (lhs u x 1 2 (by decide)) (rhs u x 1 2 (by decide)) ((h.2 1 (by decide)).add (tab_reads h _)) ((h.2 2 (by decide)).add (tab_reads h _)))
  intro k1 hk1 g0 hg0
  have hu1 := h.mono (by omega : k ≤ k1)
  apply Safe.bind (andGate_safe (lhs u x 3 4 (by decide)) (rhs u x 3 4 (by decide)) ((hu1.2 3 (by decide)).add (tab_reads hu1 _)) ((hu1.2 4 (by decide)).add (tab_reads hu1 _)))
  intro k2 hk2 g1 hg1
  have hu2 := h.mono (by omega : k ≤ k2)
  apply Safe.bind (andGate_safe (lhs u x 5 6 (by decide)) (rhs u x 5 6 (by decide)) ((hu2.2 5 (by decide)).add (tab_reads hu2 _)) ((hu2.2 6 (by decide)).add (tab_reads hu2 _)))
  intro k3 hk3 g2 hg2
  have hu3 := h.mono (by omega : k ≤ k3)
  apply Safe.bind (andGate_safe (lhs u x 7 8 (by decide)) (rhs u x 7 8 (by decide)) ((hu3.2 7 (by decide)).add (tab_reads hu3 _)) ((hu3.2 8 (by decide)).add (tab_reads hu3 _)))
  intro k4 hk4 g3 hg3
  have hu4 := h.mono (by omega : k ≤ k4)
  apply Safe.bind (andGate_safe (lhs u x 9 10 (by decide)) (rhs u x 9 10 (by decide)) ((hu4.2 9 (by decide)).add (tab_reads hu4 _)) ((hu4.2 10 (by decide)).add (tab_reads hu4 _)))
  intro k5 hk5 g4 hg4
  have hu5 := h.mono (by omega : k ≤ k5)
  apply Safe.bind (andGate_safe (lhs u y 1 2 (by decide)) (rhs u y 1 2 (by decide)) ((hu5.2 1 (by decide)).add (tab_reads hu5 _)) ((hu5.2 2 (by decide)).add (tab_reads hu5 _)))
  intro k6 hk6 g5 hg5
  have hu6 := h.mono (by omega : k ≤ k6)
  apply Safe.bind (andGate_safe (lhs u y 3 4 (by decide)) (rhs u y 3 4 (by decide)) ((hu6.2 3 (by decide)).add (tab_reads hu6 _)) ((hu6.2 4 (by decide)).add (tab_reads hu6 _)))
  intro k7 hk7 g6 hg6
  have hu7 := h.mono (by omega : k ≤ k7)
  apply Safe.bind (andGate_safe (lhs u y 5 6 (by decide)) (rhs u y 5 6 (by decide)) ((hu7.2 5 (by decide)).add (tab_reads hu7 _)) ((hu7.2 6 (by decide)).add (tab_reads hu7 _)))
  intro k8 hk8 g7 hg7
  have hu8 := h.mono (by omega : k ≤ k8)
  apply Safe.bind (andGate_safe (lhs u y 7 8 (by decide)) (rhs u y 7 8 (by decide)) ((hu8.2 7 (by decide)).add (tab_reads hu8 _)) ((hu8.2 8 (by decide)).add (tab_reads hu8 _)))
  intro k9 hk9 g8 hg8
  have hu9 := h.mono (by omega : k ≤ k9)
  apply Safe.bind (andGate_safe (lhs u y 9 10 (by decide)) (rhs u y 9 10 (by decide)) ((hu9.2 9 (by decide)).add (tab_reads hu9 _)) ((hu9.2 10 (by decide)).add (tab_reads hu9 _)))
  intro k10 hk10 g9 hg9
  apply Safe.pure
  intro k11 hk11
  have hu11 := h.mono (by omega : k ≤ k11)
  exact ⟨((((((hg0.mono (by omega : k1 ≤ k11))).add (hg1.mono (by omega : k2 ≤ k11))).add (hg2.mono (by omega : k3 ≤ k11))).add (hg3.mono (by omega : k4 ≤ k11))).add (hg4.mono (by omega : k5 ≤ k11))).add (tab_reads hu11 _), ((((((hg5.mono (by omega : k6 ≤ k11))).add (hg6.mono (by omega : k7 ≤ k11))).add (hg7.mono (by omega : k8 ≤ k11))).add (hg8.mono (by omega : k9 ≤ k11))).add (hg9.mono (by omega : k10 ≤ k11))).add (tab_reads hu11 _)⟩
theorem cell_spec (d : Mode) (u : Ctl m) (x y : ℕ → K) {j : ℕ} (h : Matches d.view u j) :
    Judge d (cell u x y) (fun w => w.1.eval d.view = x (pos d.view u j) ∧
      w.2.eval d.view = y (pos d.view u j)) := by
  unfold cell
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u x 1 2 (by decide)) (rhs u x 1 2 (by decide)))
  intro g0 hg0
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u x 3 4 (by decide)) (rhs u x 3 4 (by decide)))
  intro g1 hg1
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u x 5 6 (by decide)) (rhs u x 5 6 (by decide)))
  intro g2 hg2
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u x 7 8 (by decide)) (rhs u x 7 8 (by decide)))
  intro g3 hg3
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u x 9 10 (by decide)) (rhs u x 9 10 (by decide)))
  intro g4 hg4
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u y 1 2 (by decide)) (rhs u y 1 2 (by decide)))
  intro g5 hg5
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u y 3 4 (by decide)) (rhs u y 3 4 (by decide)))
  intro g6 hg6
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u y 5 6 (by decide)) (rhs u y 5 6 (by decide)))
  intro g7 hg7
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u y 7 8 (by decide)) (rhs u y 7 8 (by decide)))
  intro g8 hg8
  apply FourRows.Judge.bind (FourRows.Judge.gate d (lhs u y 9 10 (by decide)) (rhs u y 9 10 (by decide)))
  intro g9 hg9
  apply FourRows.Judge.pure
  have hm : 0 < m := by rcases h with ⟨hj, _, _⟩; omega
  have hj : j / m < 11 := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using h.1)
  have heq := Nat.mod_add_div j m
  have hr := h.2.2
  have h2 : (2 : K) = 0 := by decide
  have h4 : (4 : K) = 0 := by decide
  have h10 : (10 : K) = 0 := by decide
  simp only [Expression.eval, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, lhs, rhs, fix, tab_eval h, pos]
  interval_cases hv : j / m <;>
    simp only [hr, hv, ↓reduceIte, zero_add, zero_mul, one_mul, mul_zero, mul_one, delta] <;>
    constructor <;> rw [← heq] <;> ring_nf <;> simp [h2, h4, h10, Nat.add_comm]

open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsVec
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsLookup
open Solution.BabyJubJubScalarMulFixedBaseGF2.RowLookup
open Solution.BabyJubJubScalarMulFixedBaseGF2.FourRows (Mode Judge)

def column (f : ℕ → ℕ) (i j : ℕ) : K := if (f j).testBit i then 1 else 0

def block (u : Ctl m) (x y : ℕ → ℕ) : (w : ℕ) → Circuit K (Word w × Word w)
  | 0 => pure (#v[], #v[])
  | w+1 => do
    let lo ← block u x y w
    let hi ← cell u (column x w) (column y w)
    return (lo.1.push hi.1, lo.2.push hi.2)

private theorem counts (a b : ℕ) : (⟨a,a⟩ + ⟨b,b⟩ : Count) = ⟨a+b,a+b⟩ := rfl

theorem block_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ w, CostIs (block u x y w) ⟨10*w,10*w⟩
  | 0 => CostIs.pure _
  | w+1 => costIs_eq (CostIs.bind (block_cost u x y w) fun _ =>
    CostIs.bind (cell_cost u (column x w) (column y w)) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, Nat.add_zero, Nat.mul_succ])

theorem block_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ w, ElabSpec (block u x y w) (10*w)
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
    ∀ ws, CostIs (pairs u x y ws) ⟨10*pairVecBits ws,10*pairVecBits ws⟩
  | [] => CostIs.pure _
  | w :: ws => costIs_eq
    (CostIs.bind (block_cost u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w) fun _ =>
     CostIs.bind (block_cost u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     CostIs.bind (pairs_cost u x y ws) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, pairVecBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem ferms_cost (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, CostIs (ferms u x y ws) ⟨10*fermVecBits ws,10*fermVecBits ws⟩
  | [] => CostIs.pure _
  | w :: ws => costIs_eq
    (CostIs.bind (block_cost u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     CostIs.bind (ferms_cost u x y ws) fun _ => CostIs.pure _)
    (by simp only [Count.zero, counts, fermVecBits, Nat.mul_add, Nat.add_zero])

theorem rns_cost (u : Ctl m) (x y : ℕ → ℕ) :
    CostIs (rns u x y) ⟨10*muxRnsBits,10*muxRnsBits⟩ :=
  costIs_eq (CostIs.bind (block_cost u (residue (modVal .pow2 pow2W) x)
    (residue (modVal .pow2 pow2W) y) pow2W) fun _ =>
    CostIs.bind (pairs_cost u x y pairWs) fun _ =>
    CostIs.bind (ferms_cost u x y fermWs) fun _ => CostIs.pure _)
  (by simp only [Count.zero, counts, muxRnsBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem pairs_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, ElabSpec (pairs u x y ws) (10*pairVecBits ws)
  | [] => ElabSpec.pure _
  | w :: ws => ElabSpec.eq
    (ElabSpec.bind (block_elab u (residue (modVal .mers w) x) (residue (modVal .mers w) y) w) fun _ =>
     ElabSpec.bind (block_elab u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     ElabSpec.bind (pairs_elab u x y ws) fun _ => ElabSpec.pure _)
    (by simp only [pairVecBits, Nat.mul_add, Nat.add_zero, Nat.add_assoc])

theorem ferms_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ∀ ws, ElabSpec (ferms u x y ws) (10*fermVecBits ws)
  | [] => ElabSpec.pure _
  | w :: ws => ElabSpec.eq
    (ElabSpec.bind (block_elab u (residue (modVal .ferm w) x) (residue (modVal .ferm w) y) (w+1)) fun _ =>
     ElabSpec.bind (ferms_elab u x y ws) fun _ => ElabSpec.pure _)
    (by simp only [fermVecBits, Nat.mul_add, Nat.add_zero])

theorem rns_elab (u : Ctl m) (x y : ℕ → ℕ) :
    ElabSpec (rns u x y) (10*muxRnsBits) :=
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


def lowOH (u : Ctl 6144) : Word (2^11) :=
  Vector.ofFn fun i => u.oh[i.val] + u.oh[i.val + 2048] + u.oh[i.val + 4096]

theorem lowOH_reads {k : ℕ} {u : Ctl 6144} (hu : Ok (Reads k) u) : ReadsW k (lowOH u) := by
  intro i hi
  simp only [lowOH, Vector.getElem_ofFn]
  exact ((hu.1 i (by omega)).add (hu.1 (i + 2048) (by omega))).add (hu.1 (i + 4096) (by omega))

private theorem lowDigits_val (env : Environment K) (b : Word 16) :
    wordVal env (lowDigits (n := 11) 5 b) = wordVal env b % 2048 := by
  have heq : lowDigits (n := 11) 5 b = GF2Window18Opt.sliceWord b 0 11 (by decide) := by
    ext i hi
    simp [lowDigits, vpop, GF2Window18Opt.sliceWord]
  rw [heq, GF2Window18Opt.wordVal_sliceWord]
  simp [GF2Window18Opt.sliceNat]

theorem lowOH_eval (env : Environment K) (u : Ctl 6144) (b : Word 16)
    (hu : Matches env u (wordVal env b)) :
    ∀ i (hi : i < 2^11), (lowOH u)[i].eval env =
      if i = wordVal env (lowDigits (n := 11) 5 b) then 1 else 0 := by
  intro i hi
  rw [lowDigits_val]
  simp only [lowOH, Vector.getElem_ofFn, Expression.eval, hu.2.1]
  have hmod : (wordVal env b % 6144) % 2048 = wordVal env b % 2048 := by omega
  have hlt : wordVal env b % 6144 < 6144 := Nat.mod_lt _ (by decide)
  by_cases h : i = wordVal env b % 2048
  · have hh : i = wordVal env b % 6144 ∨ i + 2048 = wordVal env b % 6144 ∨ i + 4096 = wordVal env b % 6144 := by omega
    rcases hh with hh | hh | hh
    · have h1 : i + 2048 ≠ wordVal env b % 6144 := by omega
      have h2 : i + 4096 ≠ wordVal env b % 6144 := by omega
      rw [if_pos hh, if_neg h1, if_neg h2, if_pos h]
      simp
    · have h0 : i ≠ wordVal env b % 6144 := by omega
      have h2 : i + 4096 ≠ wordVal env b % 6144 := by omega
      rw [if_neg h0, if_pos hh, if_neg h2, if_pos h]
      simp
    · have h0 : i ≠ wordVal env b % 6144 := by omega
      have h1 : i + 2048 ≠ wordVal env b % 6144 := by omega
      rw [if_neg h0, if_neg h1, if_pos hh, if_pos h]
      simp
  · have h0 : i ≠ wordVal env b % 6144 := by omega
    have h1 : i + 2048 ≠ wordVal env b % 6144 := by omega
    have h2 : i + 4096 ≠ wordVal env b % 6144 := by omega
    simp [h, h0, h1, h2]

def fullWitness (u : Ctl 6144) (b : Word 16) (f : ℕ → ℕ) : Word 254 :=
  witRow (n := 11) (lowOH u) 5 b f

theorem fullWitness_reads {k : ℕ} (u : Ctl 6144) (b : Word 16) (f : ℕ → ℕ)
    (hu : Ok (Reads k) u) (hb : ReadsW k b) : ReadsW k (fullWitness u b f) :=
  witRow_reads (lowOH u) 5 b f (lowOH_reads hu) hb

theorem fullWitness_val (env : Environment K) (u : Ctl 6144) (b : Word 16) (f : ℕ → ℕ)
    (hu : Matches env u (wordVal env b)) :
    wordVal env (fullWitness u b f) = f (wordVal env b) % 2^254 :=
  witRow_val env (lowOH u) 5 b f (lowOH_eval env u b hu)

def dual (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ) : Circuit K (Row × Row) := do
  let z ← rns u x y
  return ((fullWitness u b x, z.1), (fullWitness u b y, z.2))

def dualCost := 10*muxRnsBits

theorem dual_cost (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ) :
    CostIs (dual u b x y) ⟨dualCost, dualCost⟩ := by
  unfold dual dualCost
  exact costIs_eq (CostIs.bind (rns_cost u x y) fun _ => CostIs.pure _) (by rfl)

theorem dual_elab (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ) :
    ElabSpec (dual u b x y) dualCost := by
  unfold dual dualCost
  exact (ElabSpec.bind (rns_elab u x y) fun _ => ElabSpec.pure _).eq (by omega)

theorem dual_checked {aff : Prop} (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ)
    (hu : aff → Ok Affine u) :
    Checked aff (dual u b x y) (fun z => RnsAffine z.1.2 ∧ RnsAffine z.2.2) :=
  Checked.bind (rns_checked u x y hu) fun _ hz => Checked.pure _ hz

theorem dual_safe {k : ℕ} (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ)
    (hu : Ok (Reads k) u) (hb : ReadsW k b) :
    Safe k (dual u b x y) (fun r z => (ReadsW r z.1.1 ∧ RnsReads r z.1.2) ∧
      (ReadsW r z.2.1 ∧ RnsReads r z.2.2)) :=
  Safe.bind (rns_safe u x y hu) fun _ hk _ hz =>
  Safe.pure _ fun _ hk' =>
    ⟨⟨fullWitness_reads u b x (hu.mono (le_trans hk hk')) (hb.mono (le_trans hk hk')), rnsReads_mono hk' hz.1⟩,
     ⟨fullWitness_reads u b y (hu.mono (le_trans hk hk')) (hb.mono (le_trans hk hk')), rnsReads_mono hk' hz.2⟩⟩

theorem dual_spec (d : Mode) (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ)
    (hu : Matches d.view u (wordVal d.view b)) :
    Judge d (dual u b x y) (fun z => RowSpec d.view (x (wordVal d.view b)) z.1 ∧
      RowSpec d.view (y (wordVal d.view b)) z.2) :=
  Judge.bind (rns_spec d u x y hu) fun _ hz =>
  Judge.pure _ ⟨⟨fullWitness_val d.view u b x hu, hz.1⟩, ⟨fullWitness_val d.view u b y hu, hz.2⟩⟩

theorem dual_sound (env : Environment K) (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ)
    (hu : Matches env u (wordVal env b)) :
    soundJudge env (dual u b x y) (fun z => RowSpec env (x (wordVal env b)) z.1 ∧
      RowSpec env (y (wordVal env b)) z.2) := dual_spec (.sound env) u b x y hu

theorem dual_complete (env : ProverEnvironment K) (u : Ctl 6144) (b : Word 16) (x y : ℕ → ℕ)
    (hu : Matches env.toEnvironment u (wordVal env.toEnvironment b)) :
    completeJudge env (dual u b x y) (fun z => RowSpec env.toEnvironment (x (wordVal env.toEnvironment b)) z.1 ∧
      RowSpec env.toEnvironment (y (wordVal env.toEnvironment b)) z.2) := dual_spec (.complete env) u b x y hu

end Solution.BabyJubJubScalarMulFixedBaseGF2.MixedRows
