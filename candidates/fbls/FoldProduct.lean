import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FoldCheck

/-!
The integer weights of a bilinear product may be reduced modulo the
emulated prime before synthesis. Split the reduced weights at bit 127,
then compute one dense linear form per row for each half. This uses two
multiplications per row regardless of the number of columns.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024

def Parts {m : ℕ} (env : Environment Host) (a : Fin m → Wire) (α : ℕ) (x : Fq) : Prop :=
  ∃ v : Fin m → ℤ, (∀ i, (a i).eval env = (v i : Host)) ∧
    (∀ i, |v i| < 2 ^ α) ∧ ((∑ i, (2 ^ (α * i.val) : ℤ) * v i : ℤ) : Fq) = x

def dot : (n : ℕ) → (Fin n → Wire) → (Fin n → ℕ) → Wire
  | 0, _, _ => constWire 0
  | n + 1, b, t => constWire (t 0) * b 0 + dot n (fun j => b j.succ) (fun j => t j.succ)

theorem dot_affine (n : ℕ) (b : Fin n → Wire) (t : Fin n → ℕ) (hb : ∀ j, Affine (b j)) :
    Affine (dot n b t) := by
  induction n with
  | zero => exact Affine.const _
  | succ n ih =>
    unfold dot
    exact ((hb 0).fconst_mul _).add (ih _ _ (fun j => hb j.succ))

theorem dot_reads {k n : ℕ} {b : Fin n → Wire} (t : Fin n → ℕ)
    (hb : ∀ j, Access.Reads k (b j)) : Access.Reads k (dot n b t) := by
  induction n with
  | zero => exact Access.constReads k _
  | succ n ih =>
    unfold dot
    exact Access.plus (Access.times (Access.constReads k _) (hb 0))
      (ih _ (fun j => hb j.succ))

theorem dot_eval (env : Environment Host) (n : ℕ) (b : Fin n → Wire) (t : Fin n → ℕ)
    (v : Fin n → ℤ) (hb : ∀ j, (b j).eval env = (v j : Host)) :
    (dot n b t).eval env = ((∑ j, (t j : ℤ) * v j : ℤ) : Host) := by
  induction n with
  | zero => simp [dot, constWire, circuit_norm]
  | succ n ih =>
    rw [dot, Fin.sum_univ_succ]
    simp only [circuit_norm, constWire, hb, ih _ _ _ (fun j => hb j.succ)]
    push_cast
    rfl

def form (n : ℕ) (b : Fin n → Wire) :
    (m : ℕ) → (Fin m → Wire) → (Fin m → Fin n → ℕ) → Circuit Host Wire
  | 0, _, _ => pure (constWire 0)
  | m + 1, a, t => do
    let r ← form n b m (fun i => a i.succ) (fun i => t i.succ)
    let p ← mulWire16 (a 0) (dot n b (t 0))
    return p + r

instance formCost (n : ℕ) (b : Fin n → Wire) (m : ℕ) (a : Fin m → Wire)
    (t : Fin m → Fin n → ℕ) : Cost.HasCost (form n b m a t) ⟨m, m⟩ := by
  induction m with
  | zero => unfold form; exact ⟨CostIs.pure _⟩
  | succ m ih =>
    unfold form
    exact ⟨CostIs.bind (ih (fun i => a i.succ) (fun i => t i.succ)).count fun r =>
      CostIs.bind (mulWire16Cost (a 0) (dot n b (t 0))).count fun p => CostIs.pure (p + r)⟩

instance formMeta (n : ℕ) (b : Fin n → Wire) (m : ℕ) (a : Fin m → Wire)
    (t : Fin m → Fin n → ℕ) : Metadata.Facts (form n b m a t) := by
  induction m with
  | zero => unfold form; infer_instance
  | succ m ih =>
    unfold form
    refine @Metadata.bindMetadata _ _ _ _ (ih _ _) (fun r => ?_)
    infer_instance

theorem form_checked {aff : Prop} (n : ℕ) (b : Fin n → Wire) (m : ℕ) (a : Fin m → Wire)
    (t : Fin m → Fin n → ℕ) (ha : aff → ∀ i, Affine (a i)) (hb : aff → ∀ j, Affine (b j)) :
    Shape.Checked aff (form n b m a t) Affine := by
  induction m with
  | zero => unfold form; exact Shape.Checked.pure _ fun _ => Affine.const _
  | succ m ih =>
    unfold form
    apply Shape.Checked.bind (ih _ _ (fun h i => ha h i.succ)); intro r hr
    apply Shape.Checked.bind (mulWire16_checked _ _ (fun h => ha h 0)
      (fun h => dot_affine _ _ _ (hb h))); intro p hp
    exact Shape.Checked.pure _ fun h => (hp h).add (hr h)

theorem form_safe {k n m : ℕ} {b : Fin n → Wire} {a : Fin m → Wire}
    (t : Fin m → Fin n → ℕ) (ha : ∀ i, Access.Reads k (a i)) (hb : ∀ j, Access.Reads k (b j)) :
    Access.Safe k (form n b m a t) Access.Reads := by
  induction m with
  | zero => unfold form; exact Access.Safe.pure _ fun _ _ => Access.constReads _ _
  | succ m ih =>
    unfold form
    apply Access.Safe.bind (ih _ (fun i => ha i.succ)); intro k1 h1 r hr
    apply Access.Safe.bind (mulWire16_safe (Access.readsLater (ha 0) h1)
      (Access.readsLater (dot_reads (t 0) hb) h1)); intro k2 h2 p hp
    exact Access.Safe.pure _ fun _ hm => Access.plus (Access.readsLater hp hm)
      (Access.readsLater hr (h2.trans hm))

def weighted {m n : ℕ} (v : Fin m → ℤ) (w : Fin n → ℤ) (t : Fin m → Fin n → ℕ) : ℤ :=
  ∑ i, v i * ∑ j, (t i j : ℤ) * w j

theorem form_sound (env : Environment Host) (n : ℕ) (b : Fin n → Wire) (m : ℕ)
    (a : Fin m → Wire) (t : Fin m → Fin n → ℕ) (v : Fin m → ℤ) (w : Fin n → ℤ)
    (ha : ∀ i, (a i).eval env = (v i : Host)) (hb : ∀ j, (b j).eval env = (w j : Host)) :
    soundJudge env (form n b m a t) (fun r => r.eval env = (weighted v w t : Host)) := by
  induction m with
  | zero =>
    unfold form
    exact soundJudge.pure _ (by simp [weighted, constWire, circuit_norm])
  | succ m ih =>
    unfold form
    apply soundJudge.bind (ih _ _ _ (fun i => ha i.succ)); intro r hr
    apply soundJudge.bind (mulWire16_sound env _ _); intro p hp
    apply soundJudge.pure
    simp only [circuit_norm, hp, hr, ha, dot_eval env n b _ w hb]
    unfold weighted
    rw [Fin.sum_univ_succ]
    push_cast
    rfl
theorem form_complete (env : ProverEnvironment Host) (n : ℕ) (b : Fin n → Wire) (m : ℕ)
    (a : Fin m → Wire) (t : Fin m → Fin n → ℕ) (v : Fin m → ℤ) (w : Fin n → ℤ)
    (ha : ∀ i, (a i).eval env.toEnvironment = (v i : Host)) (hb : ∀ j, (b j).eval env.toEnvironment = (w j : Host)) :
    completeJudge env (form n b m a t) (fun r => r.eval env.toEnvironment = (weighted v w t : Host)) := by
  induction m with
  | zero =>
    unfold form
    exact completeJudge.pure _ (by simp [weighted, constWire, circuit_norm])
  | succ m ih =>
    unfold form
    apply completeJudge.bind (ih _ _ _ (fun i => ha i.succ)); intro r hr
    apply completeJudge.bind (mulWire16_complete env _ _); intro p hp
    apply completeJudge.pure
    simp only [circuit_norm, hp, hr, ha, dot_eval env.toEnvironment n b _ w hb]
    unfold weighted
    rw [Fin.sum_univ_succ]
    push_cast
    rfl

def weight {m n : ℕ} (α β : ℕ) (i : Fin m) (j : Fin n) : ℕ :=
  2 ^ (α * i.val + β * j.val) % q

def lowWeight {m n : ℕ} (α β : ℕ) (i : Fin m) (j : Fin n) : ℕ :=
  weight α β i j % 2 ^ 127

def highWeight {m n : ℕ} (α β : ℕ) (i : Fin m) (j : Fin n) : ℕ :=
  weight α β i j / 2 ^ 127

/-- The coefficient mass can be bounded once, exactly, in the kernel.
The bound is independent of the witness. -/
def tableSum (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun i z => z + f i) n

theorem tableSum_eq (n : ℕ) (f : ℕ → ℕ) :
    tableSum n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [tableSum]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change tableSum n f + f n = ∑ i : Fin n, f i.val + f n
    rw [ih]

def CoeffSmall (m n α β s : ℕ) : Prop :=
  tableSum m (fun i => tableSum n (fun j => (2 ^ (α * i + β * j) % q) % 2 ^ 127)) < 2 ^ (127 + s) ∧
  tableSum m (fun i => tableSum n (fun j => (2 ^ (α * i + β * j) % q) / 2 ^ 127)) < 2 ^ (127 + s)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem small16 : CoeffSmall 16 127 16 2 10 := by
  unfold CoeffSmall; decide +kernel

set_option maxHeartbeats 4000000 in
theorem small4 : CoeffSmall 4 127 66 2 7 := by
  unfold CoeffSmall; decide +kernel

theorem weighted_bound {m n : ℕ} {v : Fin m → ℤ} {w : Fin n → ℤ} {α β s r : ℕ}
    (hv : ∀ i, |v i| < 2 ^ α) (hw : ∀ j, |w j| < 2 ^ β)
    (t : Fin m → Fin n → ℕ) (hs : (∑ i, ∑ j, t i j) < 2 ^ (r + s)) :
    |weighted v w t| < 2 ^ (r + (α + β + s)) := by
  unfold weighted
  calc
    _ ≤ ∑ i, |v i * ∑ j, (t i j : ℤ) * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (2 : ℤ) ^ α * (∑ j, (t i j : ℤ) * 2 ^ β) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul (hv i).le _ (abs_nonneg _) (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hw j).le (by positivity)
    _ = ((∑ i, ∑ j, t i j : ℕ) : ℤ) * 2 ^ α * 2 ^ β := by
      simp only [Nat.cast_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ < (2 : ℤ) ^ (r + s) * 2 ^ α * 2 ^ β := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      apply mul_lt_mul_of_pos_right _ (by positivity)
      exact_mod_cast hs
    _ = _ := by simp only [pow_add]; ring

theorem weight_eq {m n : ℕ} (α β : ℕ) (i : Fin m) (j : Fin n) :
    (lowWeight α β i j : Fq) + 2 ^ 127 * (highWeight α β i j : Fq) =
      (2 : Fq) ^ (α * i.val) * 2 ^ (β * j.val) := by
  have h : lowWeight α β i j + 2 ^ 127 * highWeight α β i j = weight α β i j :=
    Nat.mod_add_div _ _
  have hz := congrArg (fun z : ℕ => (z : Fq)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hz
  rw [hz, weight, ZMod.natCast_mod]
  push_cast
  rw [pow_add]

theorem weighted_eq {m n : ℕ} (α β : ℕ) (v : Fin m → ℤ) (w : Fin n → ℤ) :
    ((weighted v w (lowWeight α β) + 2 ^ 127 * weighted v w (highWeight α β) : ℤ) : Fq) =
    ((∑ i, (2 ^ (α * i.val) : ℤ) * v i : ℤ) : Fq) *
    ((∑ j, (2 ^ (β * j.val) : ℤ) * w j : ℤ) : Fq) := by
  unfold weighted
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination (v i : Fq) * (w j : Fq) * weight_eq α β i j

def bilinear (m n α β : ℕ) (a : Fin m → Wire) (b : Fin n → Wire) : Circuit Host H2 := do
  let l ← form n b m a (lowWeight α β)
  let h ← form n b m a (highWeight α β)
  return (l, h)

instance bilinearCost (m n α β : ℕ) (a : Fin m → Wire) (b : Fin n → Wire) :
    Cost.HasCost (bilinear m n α β a b) ⟨m + m, m + m⟩ := by
  unfold bilinear
  exact ⟨CostIs.bind (formCost _ _ _ _ _).count fun l =>
    CostIs.bind (formCost _ _ _ _ _).count fun h => CostIs.pure (l, h)⟩

instance bilinearMeta (m n α β : ℕ) (a : Fin m → Wire) (b : Fin n → Wire) :
    Metadata.Facts (bilinear m n α β a b) := by
  unfold bilinear
  infer_instance

theorem bilinear_checked {aff : Prop} (m n α β : ℕ) (a : Fin m → Wire) (b : Fin n → Wire)
    (ha : aff → ∀ i, Affine (a i)) (hb : aff → ∀ j, Affine (b j)) :
    Shape.Checked aff (bilinear m n α β a b) (fun r => Affine r.1 ∧ Affine r.2) := by
  unfold bilinear
  apply Shape.Checked.bind (form_checked _ _ _ _ _ ha hb); intro l hl
  apply Shape.Checked.bind (form_checked _ _ _ _ _ ha hb); intro h hh
  exact Shape.Checked.pure _ fun e => ⟨hl e, hh e⟩

theorem bilinear_safe {k m n : ℕ} (α β : ℕ) {a : Fin m → Wire} {b : Fin n → Wire}
    (ha : ∀ i, Access.Reads k (a i)) (hb : ∀ j, Access.Reads k (b j)) :
    Access.Safe k (bilinear m n α β a b) (fun k r => Access.Reads k r.1 ∧ Access.Reads k r.2) := by
  unfold bilinear
  apply Access.Safe.bind (form_safe _ ha hb); intro k1 h1 l hl
  apply Access.Safe.bind (form_safe _ (fun i => Access.readsLater (ha i) h1)
    (fun j => Access.readsLater (hb j) h1)); intro k2 h2 h hh
  exact Access.Safe.pure _ fun _ hk => ⟨Access.readsLater hl (h2.trans hk), Access.readsLater hh hk⟩

theorem weighted_spec {env : Environment Host} {m n α β s : ℕ} {v : Fin m → ℤ} {w : Fin n → ℤ}
    {l h : Wire} (hv : ∀ i, |v i| < 2 ^ α) (hw : ∀ j, |w j| < 2 ^ β)
    (hs : CoeffSmall m n α β s)
    (hl : l.eval env = (weighted v w (lowWeight α β) : Host))
    (hh : h.eval env = (weighted v w (highWeight α β) : Host)) :
    FoldSpec env (l, h) (α + β + s)
      (((∑ i, (2 ^ (α * i.val) : ℤ) * v i : ℤ) : Fq) *
       ((∑ j, (2 ^ (β * j.val) : ℤ) * w j : ℤ) : Fq)) := by
  simp only [CoeffSmall, tableSum_eq] at hs
  exact ⟨_, _, hl, hh, weighted_bound hv hw _ hs.1, weighted_bound hv hw _ hs.2,
    weighted_eq α β v w⟩

theorem bilinear_sound (env : Environment Host) (m n α β : ℕ)
    (a : Fin m → Wire) (b : Fin n → Wire) (x y : Fq)
    (ha : Parts env a α x) (hb : Parts env b β y) (s : ℕ) (hs : CoeffSmall m n α β s) :
    soundJudge env (bilinear m n α β a b) (fun c => FoldSpec env c (α + β + s) (x * y)) := by
  obtain ⟨v, hva, hv, rfl⟩ := ha
  obtain ⟨w, hwb, hw, rfl⟩ := hb
  unfold bilinear
  apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ hva hwb); intro l hl
  apply soundJudge.bind (form_sound env _ _ _ _ _ _ _ hva hwb); intro h hh
  exact soundJudge.pure _ (weighted_spec hv hw hs hl hh)
theorem bilinear_complete (env : ProverEnvironment Host) (m n α β : ℕ)
    (a : Fin m → Wire) (b : Fin n → Wire) (x y : Fq)
    (ha : Parts env.toEnvironment a α x) (hb : Parts env.toEnvironment b β y) (s : ℕ) (hs : CoeffSmall m n α β s) :
    completeJudge env (bilinear m n α β a b) (fun c => FoldSpec env.toEnvironment c (α + β + s) (x * y)) := by
  obtain ⟨v, hva, hv, rfl⟩ := ha
  obtain ⟨w, hwb, hw, rfl⟩ := hb
  unfold bilinear
  apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ hva hwb); intro l hl
  apply completeJudge.bind (form_complete env _ _ _ _ _ _ _ hva hwb); intro h hh
  exact completeJudge.pure _ (weighted_spec hv hw hs hl hh)
end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding
