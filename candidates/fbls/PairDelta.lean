import Solution.BabyJubJubScalarMulFixedBaseBLS12381.PairCheck


namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3
set_option maxHeartbeats 1600000

def iconst (z : ℤ) : Wire := .const (z : Host)

def sdot : (n : ℕ) → (Fin n → Wire) → (Fin n → ℤ) → Wire
  | 0, _, _ => constWire 0
  | n + 1, b, t => iconst (t 0) * b 0 + sdot n (fun j => b j.succ) (fun j => t j.succ)

theorem sdot_affine (n : ℕ) (b : Fin n → Wire) (t : Fin n → ℤ) (hb : ∀ j, Affine (b j)) :
    Affine (sdot n b t) := by
  induction n with
  | zero => exact Affine.const _
  | succ n ih =>
    unfold sdot
    exact ((hb 0).fconst_mul _).add (ih _ _ (fun j => hb j.succ))

private theorem iconst_reads (k : ℕ) (z : ℤ) : Access.Reads k (iconst z) :=
  fun _ _ _ => rfl

theorem sdot_reads {k n : ℕ} {b : Fin n → Wire} (t : Fin n → ℤ)
    (hb : ∀ j, Access.Reads k (b j)) : Access.Reads k (sdot n b t) := by
  induction n with
  | zero => exact Access.constReads k _
  | succ n ih =>
    unfold sdot
    exact Access.plus (Access.times (iconst_reads k _) (hb 0))
      (ih _ (fun j => hb j.succ))

theorem sdot_eval (env : Environment Host) (n : ℕ) (b : Fin n → Wire) (t : Fin n → ℤ)
    (v : Fin n → ℤ) (hb : ∀ j, (b j).eval env = (v j : Host)) :
    (sdot n b t).eval env = ((∑ j, t j * v j : ℤ) : Host) := by
  induction n with
  | zero => simp [sdot, constWire, circuit_norm]
  | succ n ih =>
    rw [sdot, Fin.sum_univ_succ]
    simp only [circuit_norm, iconst, hb, ih _ _ _ (fun j => hb j.succ)]
    push_cast
    rfl

def sform (n : ℕ) (b : Fin n → Wire) :
    (m : ℕ) → (Fin m → Wire) → (Fin m → Fin n → ℤ) → Circuit Host Wire
  | 0, _, _ => pure (constWire 0)
  | m + 1, a, t => do
    let r ← sform n b m (fun i => a i.succ) (fun i => t i.succ)
    let p ← mulWire16 (a 0) (sdot n b (t 0))
    return p + r

instance sformCost (n : ℕ) (b : Fin n → Wire) (m : ℕ) (a : Fin m → Wire)
    (t : Fin m → Fin n → ℤ) : Cost.HasCost (sform n b m a t) ⟨m, m⟩ := by
  induction m with
  | zero => unfold sform; exact ⟨CostIs.pure _⟩
  | succ m ih =>
    unfold sform
    exact ⟨CostIs.bind (ih (fun i => a i.succ) (fun i => t i.succ)).count fun r =>
      CostIs.bind (mulWire16Cost (a 0) (sdot n b (t 0))).count fun p => CostIs.pure (p + r)⟩

instance sformMeta (n : ℕ) (b : Fin n → Wire) (m : ℕ) (a : Fin m → Wire)
    (t : Fin m → Fin n → ℤ) : Metadata.Facts (sform n b m a t) := by
  induction m with
  | zero => unfold sform; infer_instance
  | succ m ih =>
    unfold sform
    refine @Metadata.bindMetadata _ _ _ _ (ih _ _) (fun r => ?_)
    infer_instance

theorem sform_checked {aff : Prop} (n : ℕ) (b : Fin n → Wire) (m : ℕ) (a : Fin m → Wire)
    (t : Fin m → Fin n → ℤ) (ha : aff → ∀ i, Affine (a i)) (hb : aff → ∀ j, Affine (b j)) :
    Shape.Checked aff (sform n b m a t) Affine := by
  induction m with
  | zero => unfold sform; exact Shape.Checked.pure _ fun _ => Affine.const _
  | succ m ih =>
    unfold sform
    apply Shape.Checked.bind (ih _ _ (fun h i => ha h i.succ)); intro r hr
    apply Shape.Checked.bind (mulWire16_checked _ _ (fun h => ha h 0)
      (fun h => sdot_affine _ _ _ (hb h))); intro p hp
    exact Shape.Checked.pure _ fun h => (hp h).add (hr h)

theorem sform_safe {k n m : ℕ} {b : Fin n → Wire} {a : Fin m → Wire}
    (t : Fin m → Fin n → ℤ) (ha : ∀ i, Access.Reads k (a i)) (hb : ∀ j, Access.Reads k (b j)) :
    Access.Safe k (sform n b m a t) Access.Reads := by
  induction m with
  | zero => unfold sform; exact Access.Safe.pure _ fun _ _ => Access.constReads _ _
  | succ m ih =>
    unfold sform
    apply Access.Safe.bind (ih _ (fun i => ha i.succ)); intro k1 h1 r hr
    apply Access.Safe.bind (mulWire16_safe (Access.readsLater (ha 0) h1)
      (Access.readsLater (sdot_reads (t 0) hb) h1)); intro k2 h2 p hp
    exact Access.Safe.pure _ fun _ hm => Access.plus (Access.readsLater hp hm)
      (Access.readsLater hr (h2.trans hm))

def sweighted {m n : ℕ} (v : Fin m → ℤ) (w : Fin n → ℤ) (t : Fin m → Fin n → ℤ) : ℤ :=
  ∑ i, v i * ∑ j, t i j * w j

theorem sform_sound (env : Environment Host) (n : ℕ) (b : Fin n → Wire) (m : ℕ)
    (a : Fin m → Wire) (t : Fin m → Fin n → ℤ) (v : Fin m → ℤ) (w : Fin n → ℤ)
    (ha : ∀ i, (a i).eval env = (v i : Host)) (hb : ∀ j, (b j).eval env = (w j : Host)) :
    soundJudge env (sform n b m a t) (fun r => r.eval env = (sweighted v w t : Host)) := by
  induction m with
  | zero =>
    unfold sform
    exact soundJudge.pure _ (by simp [sweighted, constWire, circuit_norm])
  | succ m ih =>
    unfold sform
    apply soundJudge.bind (ih _ _ _ (fun i => ha i.succ)); intro r hr
    apply soundJudge.bind (mulWire16_sound env _ _); intro p hp
    apply soundJudge.pure
    simp only [circuit_norm, hp, hr, ha, sdot_eval env n b _ w hb]
    unfold sweighted
    rw [Fin.sum_univ_succ]
    push_cast
    rfl

theorem sform_complete (env : ProverEnvironment Host) (n : ℕ) (b : Fin n → Wire) (m : ℕ)
    (a : Fin m → Wire) (t : Fin m → Fin n → ℤ) (v : Fin m → ℤ) (w : Fin n → ℤ)
    (ha : ∀ i, (a i).eval env.toEnvironment = (v i : Host)) (hb : ∀ j, (b j).eval env.toEnvironment = (w j : Host)) :
    completeJudge env (sform n b m a t) (fun r => r.eval env.toEnvironment = (sweighted v w t : Host)) := by
  induction m with
  | zero =>
    unfold sform
    exact completeJudge.pure _ (by simp [sweighted, constWire, circuit_norm])
  | succ m ih =>
    unfold sform
    apply completeJudge.bind (ih _ _ _ (fun i => ha i.succ)); intro r hr
    apply completeJudge.bind (mulWire16_complete env _ _); intro p hp
    apply completeJudge.pure
    simp only [circuit_norm, hp, hr, ha, sdot_eval env.toEnvironment n b _ w hb]
    unfold sweighted
    rw [Fin.sum_univ_succ]
    push_cast
    rfl

def wt (s : Bool) (i : Fin 8) (j : Fin 254) : ℕ := 2^(33*i.val+1*j.val+offset s) % q
def wtLo (s : Bool) (i : Fin 8) (j : Fin 254) : ℤ :=
  if 2 * (wt s i j % radix s) < radix s then
    ((wt s i j % radix s : ℕ) : ℤ)
  else
    ((wt s i j % radix s : ℕ) : ℤ) - (radix s : ℤ)
def wtHi (s : Bool) (i : Fin 8) (j : Fin 254) : ℤ :=
  if 2 * (wt s i j % radix s) < radix s then
    ((wt s i j / radix s : ℕ) : ℤ)
  else
    ((wt s i j / radix s : ℕ) : ℤ) + 1

def wtHiAbs (s : Bool) (i j : ℕ) : ℕ :=
  let c := 2^(33*i+1*j+offset s) % q
  if 2 * (c % radix s) < radix s then c / radix s else c / radix s + 1

/-! ### Column mass bound for the low weights

A row-wise maximum ignores that one bit vector multiplies every row.  Split the
eight rows into two blocks of four.  Inside a block the signed column sum is
bounded by the sum of its positive parts, so the block contributes at most the
maximum over its sixteen sign patterns. -/

def wtLoN (s : Bool) (i j : ℕ) : ℤ :=
  if 2 * ((2^(33*i+1*j+offset s) % q) % radix s) < radix s then
    (((2^(33*i+1*j+offset s) % q) % radix s : ℕ) : ℤ)
  else
    (((2^(33*i+1*j+offset s) % q) % radix s : ℕ) : ℤ) - (radix s : ℤ)

theorem wtLo_eq (s : Bool) (i : Fin 8) (j : Fin 254) : wtLo s i j = wtLoN s i.val j.val := by
  unfold wtLo wtLoN wt
  rfl

def centLo (s : Bool) (c : ℕ) : ℤ :=
  let r := c % radix s
  if 2 * r < radix s then (r : ℤ) else (r : ℤ) - (radix s : ℤ)

theorem centLo_wtLoN (s : Bool) (i j : ℕ) :
    centLo s (2^(33*i+offset s+j) % q) = wtLoN s i j := by
  unfold centLo wtLoN
  dsimp only
  have h : 33 * i + offset s + j = 33 * i + 1 * j + offset s := by ring
  rw [h]

def pat4 (k i : ℕ) : ℤ := if k / 2 ^ i % 2 = 0 then 1 else -1

def sums4 (t0 t1 t2 t3 : ℤ) : List ℤ :=
  (List.range 16).map (fun k => pat4 k 0 * t0 + pat4 k 1 * t1 + pat4 k 2 * t2 + pat4 k 3 * t3)

def comb : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, bs => bs.map (fun b => a + b) ++ comb as bs

def addMax : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + max b 0) :: addMax as bs

def stepAcc (acc : List ℤ) (ts : List ℤ) : List ℤ :=
  addMax acc (comb (sums4 (ts.getD 0 0) (ts.getD 1 0) (ts.getD 2 0) (ts.getD 3 0))
                   (sums4 (ts.getD 4 0) (ts.getD 5 0) (ts.getD 6 0) (ts.getD 7 0)))

def colVals (s : Bool) (cs : List ℕ) : List ℤ := cs.map (centLo s)

def csDoub (cs : List ℕ) : ℕ → List ℕ
  | 0 => cs
  | j+1 => (csDoub cs j).map (fun c => (c * 2) % q)

def grpScan (s : Bool) : ℕ → List ℕ → List ℤ → List ℤ
  | 0, _, acc => acc
  | j+1, cs, acc => grpScan s j (cs.map (fun c => (c * 2) % q)) (stepAcc acc (colVals s cs))

def startCol (s : Bool) : List ℕ := (List.range 8).map (fun k => 2^(33*k+offset s) % q)

def grpLo (s : Bool) : ℤ := (grpScan s 254 (startCol s) (List.replicate 256 0)).foldl max 0

set_option maxRecDepth 100000 in
theorem grpLo_true : grpLo true = 6811323976125956901612467205179460527137866542108867 := by
  decide +kernel
set_option maxRecDepth 100000 in
theorem grpLo_false : grpLo false = 805624669732738551564962573 := by
  decide +kernel

theorem xCap_sub_lt : (xCap - 1 : ℤ) < xCap := by norm_num [xCap]
theorem xCap_sub_pos : (0 : ℤ) < xCap - 1 := by norm_num [xCap]


theorem pat4_exists_bool : ∀ (b : Fin 4 → Bool), ∃ k : Fin 16, ∀ i : Fin 4,
    pat4 k.val i.val = if b i then -1 else 1 := by decide

theorem pat4_exists (σ : Fin 4 → ℤ) (h : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ k, k < 16 ∧ ∀ i : Fin 4, pat4 k i.val = σ i := by
  obtain ⟨k, hk⟩ := pat4_exists_bool (fun i => decide (σ i = -1))
  refine ⟨k.val, k.isLt, fun i => ?_⟩
  rw [hk i]
  rcases h i with h1 | h1 <;> simp [h1]

theorem csDoub_add (cs : List ℕ) : ∀ j j' : ℕ, csDoub (csDoub cs j) j' = csDoub cs (j + j')
  | j, 0 => by simp [csDoub]
  | j, j'+1 => by
      have h : j + (j' + 1) = j + j' + 1 := (Nat.add_assoc j j' 1).symm
      rw [h]
      have h2 : csDoub cs (j + j' + 1) = (csDoub cs (j + j')).map (fun c => (c * 2) % q) := rfl
      rw [h2, ← csDoub_add cs j j']
      rfl

theorem csDoub_startCol (s : Bool) (j : ℕ) :
    csDoub (startCol s) j = (List.range 8).map (fun k => 2^(33*k+offset s+j) % q) := by
  induction j with
  | zero => simp only [csDoub, startCol, add_zero]
  | succ j ih =>
      show (csDoub (startCol s) j).map (fun c => (c * 2) % q) = _
      rw [ih, List.map_map]
      congr 1
      funext k
      show (2^(33*k+offset s+j) % q * 2) % q = 2^(33*k+offset s+(j+1)) % q
      have hexp : 33 * k + offset s + (j + 1) = 33 * k + offset s + j + 1 := by ring
      rw [hexp, pow_succ]
      have h2 : (2:ℕ) % q = 2 := by decide
      calc (2^(33*k+offset s+j) % q * 2) % q
          = (2^(33*k+offset s+j) % q * (2 % q)) % q := by rw [h2]
        _ = (2^(33*k+offset s+j) * 2) % q := (Nat.mul_mod _ 2 q).symm

theorem colVals_csDoub (s : Bool) (j : ℕ) :
    colVals s (csDoub (startCol s) j) = (List.range 8).map (fun k => wtLoN s k j) := by
  rw [csDoub_startCol, colVals, List.map_map]
  congr 1
  funext k
  exact centLo_wtLoN s k j

def fsum (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => fsum g n + g n

theorem fsum_shift (g : ℕ → ℤ) : ∀ n : ℕ, fsum g (n+1) = g 0 + fsum (fun j' => g (j'+1)) n
  | 0 => by simp [fsum]
  | n+1 => by
      rw [fsum, fsum_shift g n, fsum]
      ring

theorem fsum_eq (g : ℕ → ℤ) (n : ℕ) : fsum g n = ∑ j : Fin n, g j.val := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [fsum, ih, Fin.val_castSucc, Fin.val_last]

theorem le_foldl_max_init (l : List ℤ) (b : ℤ) : b ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons y t ih => simp only [List.foldl_cons]; exact le_trans (le_max_left b y) (ih (max b y))

theorem le_foldl_max_mem (l : List ℤ) (a x : ℤ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons y t ih =>
      cases hx with
      | head =>
          simp only [List.foldl_cons]
          exact le_trans (le_max_right a x) (le_foldl_max_init t (max a x))
      | tail _ hm => exact ih (max a y) hm

theorem map_range256_zero : (List.range 256).map (fun _ => (0 : ℤ)) = List.replicate 256 0 := rfl

-- key: value of the combined list at index k
def pat8 (k i : ℕ) : ℤ := if i < 4 then pat4 (k / 16) i else pat4 (k % 16) (i - 4)

theorem sums4_getD (t0 t1 t2 t3 : ℤ) (k : ℕ) (hk : k < 16) :
    (sums4 t0 t1 t2 t3).getD k 0
      = pat4 k 0 * t0 + pat4 k 1 * t1 + pat4 k 2 * t2 + pat4 k 3 * t3 := by
  unfold sums4
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp

theorem comb_length (A B : List ℤ) : (comb A B).length = A.length * B.length := by
  induction A with
  | nil => simp [comb]
  | cons a as ih =>
      rw [show comb (a :: as) B = B.map (fun b => a + b) ++ comb as B from rfl]
      simp only [List.length_append, List.length_map, ih, List.length_cons]
      ring

theorem getD_append_right (l1 l2 : List ℤ) (k : ℕ) (h : l1.length ≤ k) :
    (l1 ++ l2).getD k 0 = l2.getD (k - l1.length) 0 := by
  by_cases hk : k < (l1 ++ l2).length
  · have hk2 : k - l1.length < l2.length := by rw [List.length_append] at hk; omega
    rw [List.getD_eq_getElem _ _ hk, List.getElem_append]
    have hnot : ¬ k < l1.length := by omega
    rw [dif_neg hnot, List.getD_eq_getElem _ _ hk2]
  · have hk1 : (l1 ++ l2).length ≤ k := by omega
    have hk2 : l2.length ≤ k - l1.length := by rw [List.length_append] at hk; omega
    rw [List.getD_eq_default _ _ hk1, List.getD_eq_default _ _ hk2]

theorem comb_getD (A B : List ℤ) (hB : B.length = 16) (k : ℕ) (hk : k < A.length * 16) :
    (comb A B).getD k 0 = A.getD (k / 16) 0 + B.getD (k % 16) 0 := by
  induction A generalizing k with
  | nil => simp at hk
  | cons a as ih =>
      cases B with
      | nil => simp at hB
      | cons b bs =>
        have hlen : ((b :: bs).map (fun b => a + b)).length = (b :: bs).length := List.length_map _
        have hbs : (b :: bs).length = 16 := hB
        by_cases h : k < (b :: bs).length
        · rw [show comb (a :: as) (b :: bs) = ((b :: bs).map (fun b => a + b)) ++ comb as (b :: bs) from rfl]
          rw [List.getD_append _ _ _ _ (by omega)]
          rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, ← List.getD_eq_getElem _ _ (by omega)]
          have h1 : k / 16 = 0 := by omega
          have h2 : k % 16 = k := by omega
          rw [h1, h2]
          rfl
        · have hge : (b :: bs).length ≤ k := by omega
          rw [show comb (a :: as) (b :: bs) = ((b :: bs).map (fun b => a + b)) ++ comb as (b :: bs) from rfl]
          rw [getD_append_right _ _ _ (by omega)]
          have hsub : k - (List.map (fun b => a + b) (b :: bs)).length = k - 16 := by rw [hlen, hbs]
          rw [hsub]
          have hk' : k - 16 < as.length * 16 := by
            simp only [List.length_cons] at hk ⊢; omega
          rw [ih (k - 16) hk']
          have hdiv : (k - 16) / 16 = k / 16 - 1 := by omega
          have hmod : (k - 16) % 16 = k % 16 := by omega
          rw [hdiv, hmod]
          congr 1
          have h2 : k / 16 = (k / 16 - 1) + 1 := by omega
          conv_rhs => rw [h2, List.getD_cons_succ]

def patSum8 (k : ℕ) (ts : List ℤ) : ℤ :=
  pat4 (k / 16) 0 * ts.getD 0 0 + pat4 (k / 16) 1 * ts.getD 1 0
  + pat4 (k / 16) 2 * ts.getD 2 0 + pat4 (k / 16) 3 * ts.getD 3 0
  + pat4 (k % 16) 0 * ts.getD 4 0 + pat4 (k % 16) 1 * ts.getD 5 0
  + pat4 (k % 16) 2 * ts.getD 6 0 + pat4 (k % 16) 3 * ts.getD 7 0

theorem addMax_length : ∀ (a b : List ℤ), a.length = b.length → (addMax a b).length = a.length
  | [], [], _ => by simp [addMax]
  | a :: as, b :: bs, h => by simp only [addMax, List.length_cons]; rw [addMax_length as bs (by simp at h; omega)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem addMax_getD : ∀ (a b : List ℤ), a.length = b.length → ∀ k, k < a.length →
    (addMax a b).getD k 0 = a.getD k 0 + max (b.getD k 0) 0
  | [], [], _, k, hk => by simp at hk
  | a :: as, b :: bs, h, k, hk => by
      cases k with
      | zero => simp [addMax]
      | succ k' =>
          simp only [addMax, List.getD_cons_succ]
          exact addMax_getD as bs (by simp at h; omega) k' (by simp at hk; omega)
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

theorem comb_len16 (A B : List ℤ) (hA : A.length = 16) (hB : B.length = 16) :
    (comb A B).length = 256 := by
  rw [comb_length, hA, hB]

theorem sums4_len (a b c d : ℤ) : (sums4 a b c d).length = 16 := by simp [sums4]

theorem stepAcc_length (acc : List ℤ) (hacc : acc.length = 256) (ts : List ℤ) :
    (stepAcc acc ts).length = 256 := by
  rw [stepAcc, addMax_length _ _ (by rw [hacc, comb_len16 _ _ (sums4_len _ _ _ _) (sums4_len _ _ _ _)]), hacc]

theorem stepAcc_getD (acc : List ℤ) (hacc : acc.length = 256) (ts : List ℤ) (k : ℕ) (hk : k < 256) :
    (stepAcc acc ts).getD k 0 = acc.getD k 0 + max (patSum8 k ts) 0 := by
  have hlen : (comb (sums4 (ts.getD 0 0) (ts.getD 1 0) (ts.getD 2 0) (ts.getD 3 0))
                      (sums4 (ts.getD 4 0) (ts.getD 5 0) (ts.getD 6 0) (ts.getD 7 0))).length = 256 :=
    comb_len16 _ _ (sums4_len _ _ _ _) (sums4_len _ _ _ _)
  rw [stepAcc, addMax_getD acc _ (by rw [hacc, hlen]) k (by rw [hacc]; exact hk)]
  congr 2
  show (comb (sums4 (ts.getD 0 0) (ts.getD 1 0) (ts.getD 2 0) (ts.getD 3 0))
             (sums4 (ts.getD 4 0) (ts.getD 5 0) (ts.getD 6 0) (ts.getD 7 0))).getD k 0 = patSum8 k ts
  rw [comb_getD _ _ (sums4_len _ _ _ _) k (by rw [sums4_len]; omega)]
  rw [sums4_getD _ _ _ _ (k / 16) (by omega), sums4_getD _ _ _ _ (k % 16) (by omega)]
  unfold patSum8
  ring

theorem grpScan_length (s : Bool) (j : ℕ) (cs : List ℕ) (acc : List ℤ) (hacc : acc.length = 256) :
    (grpScan s j cs acc).length = 256 := by
  induction j generalizing cs acc with
  | zero => exact hacc
  | succ j ih => exact ih _ _ (stepAcc_length acc hacc (colVals s cs))

theorem grpScan_getD (s : Bool) (j : ℕ) (cs : List ℕ) (acc : List ℤ) (hacc : acc.length = 256)
    (k : ℕ) (hk : k < 256) :
    (grpScan s j cs acc).getD k 0
      = acc.getD k 0 + fsum (fun j' => max (patSum8 k (colVals s (csDoub cs j'))) 0) j := by
  induction j generalizing cs acc with
  | zero => simp [grpScan, fsum]
  | succ j ih =>
      show (grpScan s j (csDoub cs 1) (stepAcc acc (colVals s cs))).getD k 0 = _
      rw [ih (csDoub cs 1) _ (stepAcc_length acc hacc (colVals s cs))]
      rw [stepAcc_getD acc hacc (colVals s cs) k hk]
      rw [fsum_shift (fun j' => max (patSum8 k (colVals s (csDoub cs j'))) 0) j]
      have h0 : csDoub cs 0 = cs := rfl
      rw [h0]
      have h1 : ∀ j' : ℕ, csDoub (csDoub cs 1) j' = csDoub cs (j' + 1) := by
        intro j'; rw [csDoub_add, Nat.add_comm]
      simp only [h1]
      ring

theorem grpScan_map (s : Bool) (cs : List ℕ) (f : ℕ → ℤ) :
    grpScan s 254 cs ((List.range 256).map f)
      = (List.range 256).map (fun k =>
          f k + fsum (fun j' => max (patSum8 k (colVals s (csDoub cs j'))) 0) 254) := by
  apply List.ext_getElem
  · rw [grpScan_length _ _ _ _ (by simp), List.length_map, List.length_range]
  · intro k h1 h2
    have hk : k < 256 := by simpa using h2
    rw [← List.getD_eq_getElem _ _ h1, grpScan_getD s 254 cs _ (by simp) k hk]
    rw [← List.getD_eq_getElem _ _ h2]
    have hf : ((List.range 256).map f).getD k 0 = f k := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    rw [hf]
    have hf2 : ((List.range 256).map (fun k =>
        f k + fsum (fun j' => max (patSum8 k (colVals s (csDoub cs j'))) 0) 254)).getD k 0
        = f k + fsum (fun j' => max (patSum8 k (colVals s (csDoub cs j'))) 0) 254 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    rw [hf2]

theorem grpLo_ge (s : Bool) (k : ℕ) (hk : k < 256) :
    fsum (fun j' => max (patSum8 k (colVals s (csDoub (startCol s) j'))) 0) 254 ≤ grpLo s := by
  have hmap := grpScan_map s (startCol s) (fun _ => (0 : ℤ))
  rw [map_range256_zero] at hmap
  have hgrp : grpLo s
      = ((List.range 256).map (fun k =>
          0 + fsum (fun j' => max (patSum8 k (colVals s (csDoub (startCol s) j'))) 0) 254)).foldl max 0 := by
    show (grpScan s 254 (startCol s) (List.replicate 256 0)).foldl max 0 = _
    rw [← hmap]
  rw [hgrp]
  have hmem : (0 + fsum (fun j' => max (patSum8 k (colVals s (csDoub (startCol s) j'))) 0) 254)
      ∈ (List.range 256).map (fun k =>
          0 + fsum (fun j' => max (patSum8 k (colVals s (csDoub (startCol s) j'))) 0) 254) :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have h := le_foldl_max_mem _ 0 _ hmem
  omega

theorem grpLo_pos (s : Bool) : (0 : ℤ) < grpLo s := by
  cases s
  · rw [grpLo_false]; norm_num
  · rw [grpLo_true]; norm_num

theorem colVals_start (s : Bool) (j : ℕ) :
    colVals s (csDoub (startCol s) j) = (List.range 8).map (fun k => wtLoN s k j) :=
  colVals_csDoub s j

theorem getD_range8 (f : ℕ → ℤ) (i : ℕ) (hi : i < 8) :
    ((List.range 8).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]

theorem pat8_exists (σ : Fin 8 → ℤ) (h : ∀ i, σ i = 1 ∨ σ i = -1) :
    ∃ k, k < 256 ∧ ∀ i : Fin 8, pat8 k i.val = σ i := by
  have h1 : ∀ i : Fin 4, (fun j : Fin 4 => σ ⟨j.val, by omega⟩) i = 1 ∨ (fun j : Fin 4 => σ ⟨j.val, by omega⟩) i = -1 :=
    fun i => h ⟨i.val, by omega⟩
  have h2 : ∀ i : Fin 4, (fun j : Fin 4 => σ ⟨4 + j.val, by omega⟩) i = 1 ∨ (fun j : Fin 4 => σ ⟨4 + j.val, by omega⟩) i = -1 :=
    fun i => h ⟨4 + i.val, by omega⟩
  obtain ⟨k1, hk1, hp1⟩ := pat4_exists _ h1
  obtain ⟨k2, hk2, hp2⟩ := pat4_exists _ h2
  refine ⟨16 * k1 + k2, by omega, fun i => ?_⟩
  by_cases hi : i.val < 4
  · have h := hp1 ⟨i.val, hi⟩
    simp only [pat8, hi, ↓reduceIte]
    rw [show (16 * k1 + k2) / 16 = k1 from by omega]
    exact h
  · have h := hp2 ⟨i.val - 4, by omega⟩
    simp only [pat8, hi, ↓reduceIte]
    rw [show (16 * k1 + k2) % 16 = k2 from by omega]
    have hfin : (⟨4 + (i.val - 4), by omega⟩ : Fin 8) = i := by
      apply Fin.ext; simp only; omega
    exact h.trans (congrArg σ hfin)

theorem patSum8_colVals (s : Bool) (j : ℕ) (k : ℕ) :
    patSum8 k (colVals s (csDoub (startCol s) j))
      = pat4 (k / 16) 0 * wtLoN s 0 j
        + pat4 (k / 16) 1 * wtLoN s 1 j
        + pat4 (k / 16) 2 * wtLoN s 2 j
        + pat4 (k / 16) 3 * wtLoN s 3 j
        + pat4 (k % 16) 0 * wtLoN s 4 j
        + pat4 (k % 16) 1 * wtLoN s 5 j
        + pat4 (k % 16) 2 * wtLoN s 6 j
        + pat4 (k % 16) 3 * wtLoN s 7 j := by
  rw [colVals_csDoub]
  unfold patSum8
  have g0 := getD_range8 (fun i => wtLoN s i j) 0 (by decide)
  have g1 := getD_range8 (fun i => wtLoN s i j) 1 (by decide)
  have g2 := getD_range8 (fun i => wtLoN s i j) 2 (by decide)
  have g3 := getD_range8 (fun i => wtLoN s i j) 3 (by decide)
  have g4 := getD_range8 (fun i => wtLoN s i j) 4 (by decide)
  have g5 := getD_range8 (fun i => wtLoN s i j) 5 (by decide)
  have g6 := getD_range8 (fun i => wtLoN s i j) 6 (by decide)
  have g7 := getD_range8 (fun i => wtLoN s i j) 7 (by decide)
  rw [g0, g1, g2, g3, g4, g5, g6, g7]

theorem sum8_eq (s : Bool) {σ : Fin 8 → ℤ} {j : Fin 254} {k : ℕ}
    (hpat : ∀ i : Fin 8, pat8 k i.val = σ i) :
    (∑ i : Fin 8, σ i * wtLo s i j) = patSum8 k (colVals s (csDoub (startCol s) j.val)) := by
  rw [patSum8_colVals, Fin.sum_univ_eight, ← hpat 0, ← hpat 1, ← hpat 2, ← hpat 3,
    ← hpat 4, ← hpat 5, ← hpat 6, ← hpat 7]
  have hp0 : pat8 k (0:Fin 8).val = pat4 (k / 16) 0 := by simp [pat8]
  have hp1 : pat8 k (1:Fin 8).val = pat4 (k / 16) 1 := by simp [pat8]
  have hp2 : pat8 k (2:Fin 8).val = pat4 (k / 16) 2 := by simp [pat8]
  have hp3 : pat8 k (3:Fin 8).val = pat4 (k / 16) 3 := by simp [pat8]
  have hp4 : pat8 k (4:Fin 8).val = pat4 (k % 16) 0 := by simp [pat8]
  have hp5 : pat8 k (5:Fin 8).val = pat4 (k % 16) 1 := by simp [pat8]
  have hp6 : pat8 k (6:Fin 8).val = pat4 (k % 16) 2 := by simp [pat8]
  have hp7 : pat8 k (7:Fin 8).val = pat4 (k % 16) 3 := by simp [pat8]
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7]
  rw [wtLo_eq s 0 j, wtLo_eq s 1 j, wtLo_eq s 2 j, wtLo_eq s 3 j,
      wtLo_eq s 4 j, wtLo_eq s 5 j, wtLo_eq s 6 j, wtLo_eq s 7 j]
  have n0 : (0:Fin 8).val = 0 := rfl
  have n1 : (1:Fin 8).val = 1 := rfl
  have n2 : (2:Fin 8).val = 2 := rfl
  have n3 : (3:Fin 8).val = 3 := rfl
  have n4 : (4:Fin 8).val = 4 := rfl
  have n5 : (5:Fin 8).val = 5 := rfl
  have n6 : (6:Fin 8).val = 6 := rfl
  have n7 : (7:Fin 8).val = 7 := rfl
  rw [n0, n1, n2, n3, n4, n5, n6, n7]

theorem boundLo (s : Bool) {v : Fin 8 → ℤ} {w : Fin 254 → ℤ}
    (hv : ∀ i, |v i| < xCap) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
    |sweighted v w (wtLo s)| < loMass s * xCap := by
  have hlo : loMass s = grpLo s := by
    cases s
    · exact grpLo_false.symm
    · exact grpLo_true.symm
  rw [hlo]
  set R : Fin 8 → ℤ := fun i => ∑ j : Fin 254, wtLo s i j * w j with hR
  have h1 : |sweighted v w (wtLo s)| ≤ (xCap - 1) * ∑ i : Fin 8, |R i| := by
    have hs : sweighted v w (wtLo s) = ∑ i : Fin 8, v i * R i := rfl
    rw [hs]
    calc |∑ i : Fin 8, v i * R i| ≤ ∑ i : Fin 8, |v i * R i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 8, |v i| * |R i| := by simp only [abs_mul]
      _ ≤ ∑ i : Fin 8, (xCap - 1) * |R i| := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul_of_nonneg_right (Int.le_sub_one_of_lt (hv i)) (abs_nonneg _)
      _ = (xCap - 1) * ∑ i : Fin 8, |R i| := by rw [Finset.mul_sum]
  have h2 : ∑ i : Fin 8, |R i| ≤ grpLo s := by
    set σ : Fin 8 → ℤ := fun i => if 0 ≤ R i then 1 else -1 with hσ
    have hsig : ∀ i, |R i| = σ i * R i := by
      intro i
      simp only [hσ]
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (by omega)]; ring
    have hval : ∀ i, σ i = 1 ∨ σ i = -1 := by
      intro i; simp only [hσ]; split_ifs <;> simp
    obtain ⟨k, hk, hpat⟩ := pat8_exists σ hval
    rw [show ∑ i : Fin 8, |R i| = ∑ i : Fin 8, σ i * R i from
      Finset.sum_congr rfl (fun i _ => hsig i)]
    have h4 : ∑ i : Fin 8, σ i * R i
        = ∑ j : Fin 254, (∑ i : Fin 8, σ i * wtLo s i j) * w j := by
      have step1 : ∑ i : Fin 8, σ i * R i
          = ∑ i : Fin 8, ∑ j : Fin 254, σ i * (wtLo s i j * w j) := by
        apply Finset.sum_congr rfl; intro i _
        simp only [hR]
        rw [Finset.mul_sum]
      rw [step1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      ring
    rw [h4]
    have h5 : ∑ j : Fin 254, (∑ i : Fin 8, σ i * wtLo s i j) * w j
        ≤ ∑ j : Fin 254, max (∑ i : Fin 8, σ i * wtLo s i j) 0 := by
      apply Finset.sum_le_sum; intro j _
      have hwj := hw j
      by_cases hc : 0 ≤ ∑ i : Fin 8, σ i * wtLo s i j
      · rw [max_eq_left hc]
        calc (∑ i : Fin 8, σ i * wtLo s i j) * w j
            ≤ (∑ i : Fin 8, σ i * wtLo s i j) * 1 := mul_le_mul_of_nonneg_left hwj.2 hc
          _ = _ := mul_one _
      · rw [max_eq_right (by omega)]
        exact mul_nonpos_of_nonpos_of_nonneg (by omega) hwj.1
    have h6 : ∑ j : Fin 254, max (∑ i : Fin 8, σ i * wtLo s i j) 0
        ≤ fsum (fun j' => max (patSum8 k (colVals s (csDoub (startCol s) j'))) 0) 254 := by
      rw [fsum_eq]
      apply Finset.sum_le_sum; intro j _
      rw [sum8_eq s (j := j) (k := k) hpat]
    exact le_trans h5 (le_trans h6 (grpLo_ge s k hk))
  calc |sweighted v w (wtLo s)| ≤ (xCap - 1) * ∑ i : Fin 8, |R i| := h1
    _ ≤ (xCap - 1) * grpLo s := mul_le_mul_of_nonneg_left h2 xCap_sub_pos.le
    _ < grpLo s * xCap := by
        rw [mul_comm (xCap - 1) (grpLo s)]
        exact mul_lt_mul_of_pos_left xCap_sub_lt (grpLo_pos s)

theorem wtHi_natAbs (s : Bool) (i : Fin 8) (j : Fin 254) :
    (wtHi s i j).natAbs = wtHiAbs s i.val j.val := by
  unfold wtHi wtHiAbs wt
  dsimp only
  by_cases h : 2 * ((2 ^ (33 * i.val + 1 * j.val + offset s) % q) % radix s) < radix s
  · simp only [h, ↓reduceIte, Int.natAbs_natCast]
  · simp only [h, ↓reduceIte]
    rw [show ((2 ^ (33 * i.val + 1 * j.val + offset s) % q / radix s : ℕ) : ℤ) + 1 =
      ((2 ^ (33 * i.val + 1 * j.val + offset s) % q / radix s + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact Int.natAbs_natCast _

set_option maxHeartbeats 12000000 in
theorem wtMass (s : Bool) :
    (tableSum 8 (fun i => tableSum 254 (fun j => wtHiAbs s i j)) : ℤ) = hiMass s := by
  cases s <;> decide +kernel

theorem wtHi_sum (s : Bool) :
    ((∑ i : Fin 8, ∑ j : Fin 254, (wtHi s i j).natAbs : ℕ) : ℤ) = hiMass s := by
  have ht := wtMass s
  simp only [tableSum_eq] at ht
  convert ht using 2
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  exact wtHi_natAbs s i j

theorem singleDigits_bits {env : Environment Host} {x : Lam} {v : ℕ} (h : LamAt env x v) :
    ∃ w : Fin 254 → ℤ,
      (∀ j, (singleDigits x j).eval env = (w j : Host)) ∧
      (∀ j, 0 ≤ w j ∧ w j ≤ 1) ∧
      ((∑ j, (2 ^ (1 * j.val) : ℤ) * w j : ℤ) : Fq) = (v : Fq) := by
  obtain ⟨-,k,rfl,hlt,hmap⟩ := h
  refine ⟨fun i => ((k.val / 2 ^ (1 * i.val) % 2 : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro i
    rw [Int.cast_natCast]
    exact (bitsSum_eval env x.2 k hlt hmap (1 * i.val) 1 (by omega) (by decide)).2
  · intro i
    constructor
    · exact Int.natCast_nonneg _
    · exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.mod_lt (k.val / 2 ^ (1 * i.val)) (show 0 < 2 by decide)))
  · have he := single_partial 254 k.val
    rw [Nat.div_eq_of_lt (show k.val < 2 ^ (1 * 254) from hlt), mul_zero, add_zero] at he
    have hz : (∑ i : Fin 254, (2 ^ (1 * i.val) : ℤ) * ((k.val / 2 ^ (1 * i.val) % 2 : ℕ) : ℤ)) =
        (k.val : ℤ) := by exact_mod_cast he
    rw [hz, Int.cast_natCast]

theorem boundBit {r c : ℕ} {v : Fin r → ℤ} {w : Fin c → ℤ}
    (hv : ∀ i, |v i| < xCap) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (t : Fin r → Fin c → ℤ) {m : ℤ}
    (hs : (∑ i, max (∑ j, max (t i j) 0) (∑ j, max (-(t i j)) 0)) = m) (hm : 0 < m) :
    |sweighted v w t| < m*xCap := by
  unfold sweighted
  calc
    _ ≤ ∑ i, |v i * ∑ j, t i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (xCap-1) * max (∑ j, max (t i j) 0) (∑ j, max (-(t i j)) 0) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hv' : |v i| ≤ xCap - 1 := Int.le_sub_one_of_lt (hv i)
      apply mul_le_mul hv' _ (abs_nonneg _) (by decide)
      rw [abs_le]
      constructor
      · have hlow : ∀ j : Fin c, -(max (-(t i j)) 0) ≤ t i j * w j := by
          intro j; have ⟨h0, h1⟩ := hw j; by_cases ht : 0 ≤ t i j
          · rw [max_eq_right (by omega)]; nlinarith
          · rw [max_eq_left (by omega)]; nlinarith
        calc
          -max (∑ j, max (t i j) 0) (∑ j, max (-(t i j)) 0)
            ≤ -(∑ j, max (-(t i j)) 0) := neg_le_neg (le_max_right _ _)
          _ = ∑ j, -(max (-(t i j)) 0) := by rw [Finset.sum_neg_distrib]
          _ ≤ ∑ j, t i j * w j := Finset.sum_le_sum (fun j _ => hlow j)
      · have hhi : ∀ j : Fin c, t i j * w j ≤ max (t i j) 0 := by
          intro j; have ⟨h0, h1⟩ := hw j; by_cases ht : 0 ≤ t i j
          · rw [max_eq_left ht]; nlinarith
          · rw [max_eq_right (by omega)]; nlinarith
        calc
          ∑ j, t i j * w j ≤ ∑ j, max (t i j) 0 := Finset.sum_le_sum (fun j _ => hhi j)
          _ ≤ max (∑ j, max (t i j) 0) (∑ j, max (-(t i j)) 0) := le_max_left _ _
    _ = (∑ i, max (∑ j, max (t i j) 0) (∑ j, max (-(t i j)) 0)) * (xCap-1) := by
      rw [← Finset.mul_sum, mul_comm]
    _ < _ := by rw [hs]; exact mul_lt_mul_of_pos_left (by omega) hm

theorem bound {r c : ℕ} {v : Fin r → ℤ} {w : Fin c → ℤ}
    (hv : ∀ i, |v i| < xCap) (hw : ∀ j, |w j| < 2 ^ 1)
    (t : Fin r → Fin c → ℤ) {m : ℤ} (hs : ((∑ i, ∑ j, (t i j).natAbs : ℕ) : ℤ) = m) (hm : 0 < m) :
    |sweighted v w t| < m*xCap := by
  unfold sweighted
  calc
    _ ≤ ∑ i, |v i * ∑ j, t i j * w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (xCap-1) * (∑ j, ((t i j).natAbs : ℤ) * 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hv' : |v i| ≤ xCap - 1 := Int.le_sub_one_of_lt (hv i)
      apply mul_le_mul hv' _ (abs_nonneg _) (by decide)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (by have := hw j; omega) (by positivity)
    _ = ((∑ i, ∑ j, (t i j).natAbs : ℕ) : ℤ) * (xCap-1) * 1 := by
      simp only [Nat.cast_sum, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ < _ := by rw [hs,mul_one]; exact mul_lt_mul_of_pos_left (by omega) hm

theorem wt_eq (s : Bool) (i : Fin 8) (j : Fin 254) :
    (wtLo s i j : Fq) + (radix s : Fq) * (wtHi s i j : Fq) =
      (scale s : Fq)*((2 : Fq)^(33*i.val) * 2^(1*j.val)) := by
  have h : wtLo s i j + (radix s : ℤ) * wtHi s i j = (wt s i j : ℤ) := by
    unfold wtLo wtHi
    have hd : ((wt s i j % radix s : ℕ) : ℤ) + (radix s : ℤ) * ((wt s i j / radix s : ℕ) : ℤ) = (wt s i j : ℤ) := by
      exact_mod_cast Nat.mod_add_div (wt s i j) (radix s)
    by_cases hcond : 2 * (wt s i j % radix s) < radix s
    · simp only [hcond, ↓reduceIte]; exact hd
    · simp only [hcond, ↓reduceIte]; linarith
  have hz := congrArg (fun z : ℤ => (z : Fq)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at hz
  rw [hz,wt,ZMod.natCast_mod,scale]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  ring

theorem value_eq (s : Bool) (v : Fin 8 → ℤ) (w : Fin 254 → ℤ) :
    ((sweighted v w (wtLo s) + (radix s : ℤ) * sweighted v w (wtHi s) : ℤ) : Fq) =
    (scale s : Fq) * (((∑ i, (2 ^ (33 * i.val) : ℤ) * v i : ℤ) : Fq) *
    ((∑ j, (2 ^ (1 * j.val) : ℤ) * w j : ℤ) : Fq)) := by
  unfold sweighted
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  linear_combination (v i : Fq) * (w j : Fq) * wt_eq s i j

def delta (s : Bool) (lam : Lam) (x y : WideX) : Circuit Host H2 := do
  let l ← sform 254 (singleDigits lam) 8 (fun i => x i - y i) (wtLo s)
  let h ← sform 254 (singleDigits lam) 8 (fun i => x i - y i) (wtHi s)
  return (l,h)

instance deltaCost (s : Bool) (lam : Lam) (x y : WideX) :
    Cost.HasCost (delta s lam x y) ⟨16,16⟩ := by
  unfold delta
  exact ⟨CostIs.bind (sformCost _ _ _ _ _).count fun l =>
    CostIs.bind (sformCost _ _ _ _ _).count fun h => CostIs.pure (l,h)⟩

instance deltaMeta (s : Bool) (lam : Lam) (x y : WideX) :
    Metadata.Facts (delta s lam x y) := by unfold delta; infer_instance

theorem delta_checked {aff : Prop} (s : Bool) {lam : Lam} {x y : WideX}
    (hl : aff → LamAffine lam) (hx : aff → ∀ i, Affine (x i)) (hy : aff → ∀ i, Affine (y i)) :
    Shape.Checked aff (delta s lam x y) H2Affine := by
  have ha : aff → ∀ i, Affine (x i - y i) := fun a i => (hx a i).sub (hy a i)
  have hb := fun a => singleDigits_affine (hl a)
  unfold delta
  apply Shape.Checked.bind (sform_checked _ _ _ _ _ ha hb); intro l hl'
  apply Shape.Checked.bind (sform_checked _ _ _ _ _ ha hb); intro h hh
  exact Shape.Checked.pure _ fun a => ⟨hl' a, hh a⟩

theorem delta_safe {k : ℕ} (s : Bool) {lam : Lam} {x y : WideX}
    (hl : LamReads k lam) (hx : ∀ i, Access.Reads k (x i)) (hy : ∀ i, Access.Reads k (y i)) :
    Access.Safe k (delta s lam x y) H2Reads := by
  have ha := fun i => Access.minus (hx i) (hy i)
  have hb := singleDigits_reads hl
  unfold delta
  apply Access.Safe.bind (sform_safe _ ha hb); intro k1 h1 l hl'
  apply Access.Safe.bind (sform_safe _ (fun i => Access.readsLater (ha i) h1)
    (fun j => Access.readsLater (hb j) h1)); intro k2 h2 h hh
  exact Access.Safe.pure _ fun _ hk => ⟨Access.readsLater hl' (h2.trans hk), Access.readsLater hh hk⟩

theorem delta_sound (env : Environment Host) (b : Bool) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env lam l) (hx : WideAt env x r X) (hy : WideAt env y s Y)
    (hr : r + s ≤ 22) :
    soundJudge env (delta b lam x y) (fun c => At env b c (loMass b*xCap) (hiMass b*xCap) ((X - Y) * l)) := by
  obtain ⟨v, hva, hv, he⟩ := wide_difference hx hy hr
  obtain ⟨w, hwb, hwb01, rfl'⟩ := singleDigits_bits hl
  have hw : ∀ j, |w j| < 2 ^ 1 := fun j => by have := hwb01 j; rw [abs_lt]; omega
  unfold delta
  apply soundJudge.bind (sform_sound env _ _ _ _ _ _ _ hva hwb); intro l' hl'
  apply soundJudge.bind (sform_sound env _ _ _ _ _ _ _ hva hwb); intro h hh
  exact soundJudge.pure _ ⟨_,_,hl',hh, boundLo b hv hwb01,
    bound hv hw (wtHi b) (wtHi_sum b) (by cases b <;> decide), by rw [value_eq b v w,he,rfl']⟩

theorem delta_complete (env : ProverEnvironment Host) (b : Bool) {lam : Lam} {x y : WideX} {l r s : ℕ} {X Y : Fq}
    (hl : LamAt env.toEnvironment lam l) (hx : WideAt env.toEnvironment x r X) (hy : WideAt env.toEnvironment y s Y)
    (hr : r + s ≤ 22) :
    completeJudge env (delta b lam x y) (fun c => At env.toEnvironment b c (loMass b*xCap) (hiMass b*xCap) ((X - Y) * l)) := by
  obtain ⟨v, hva, hv, he⟩ := wide_difference hx hy hr
  obtain ⟨w, hwb, hwb01, rfl'⟩ := singleDigits_bits hl
  have hw : ∀ j, |w j| < 2 ^ 1 := fun j => by have := hwb01 j; rw [abs_lt]; omega
  unfold delta
  apply completeJudge.bind (sform_complete env _ _ _ _ _ _ _ hva hwb); intro l' hl'
  apply completeJudge.bind (sform_complete env _ _ _ _ _ _ _ hva hwb); intro h hh
  exact completeJudge.pure _ ⟨_,_,hl',hh, boundLo b hv hwb01,
    bound hv hw (wtHi b) (wtHi_sum b) (by cases b <;> decide), by rw [value_eq b v w,he,rfl']⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Folding.Paired
