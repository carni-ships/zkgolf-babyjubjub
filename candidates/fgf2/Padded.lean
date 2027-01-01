import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul
namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMul

namespace Pad

private theorem tap_join {N : ℕ} (x : Word N) (t d : ℕ) :
    sliceWord 0 t x ++ sliceWord t d x = sliceWord 0 (t+d) x := by
  ext i hi
  by_cases hl : i < t
  · rw [Vector.getElem_append_left hl]
    simp [sliceWord]
  · rw [Vector.getElem_append_right (by omega) (by omega)]
    simp [sliceWord, Nat.add_sub_of_le (show t ≤ i by omega)]

private theorem tap_extend (env : Environment K) {N m : ℕ} (x : Word N) (hm : N ≤ m) :
    wordVal env (sliceWord 0 m x) = wordVal env x := by
  rw [wordVal_eq_sum, wordVal_eq_sum]
  symm
  refine Finset.sum_congr rfl (g := fun i => (((sliceWord 0 m x)[i]?.getD 0).eval env).val * 2 ^ i) ?_
    |>.trans (Finset.sum_subset (Finset.range_mono hm) ?_)
  · intro i hi
    have h := Finset.mem_range.mp hi
    have hi' : i < m := by omega
    simp [sliceWord, h, hi']
  · intro i hi hn
    have h := Finset.mem_range.mp hi
    have hi' : ¬i < N := by simpa using hn
    simp [sliceWord, h, hi', Expression.eval]

private theorem tap_aff_append {a b : ℕ} {u : Word a} {v : Word b}
    (hu : GF2Core.AffineW u) (hv : GF2Core.AffineW v) : GF2Core.AffineW (u ++ v) := by
  intro i hi
  by_cases h : i < a
  · rw [Vector.getElem_append_left h]; exact hu i h
  · rw [Vector.getElem_append_right (by omega) (by omega)]; exact hv _ (by omega)

private theorem tap_read_append {k a b : ℕ} {u : Word a} {v : Word b}
    (hu : ReadsW k u) (hv : ReadsW k v) : ReadsW k (u ++ v) := by
  intro i hi
  by_cases h : i < a
  · rw [Vector.getElem_append_left h]; exact hu i h
  · rw [Vector.getElem_append_right (by omega) (by omega)]; exact hv _ (by omega)

/- Put the high digits of a public offset above the real input. When the
   low digits overlap, their outgoing carry selects between two constants.
   Both branches of that last select are free over the binary field. -/
def high (t : ℕ) := (t+1).log2 + 1

def choose (t : ℕ) (b : Wire) : Word (high t) :=
  Vector.ofFn fun i : Fin (high t) =>
    (bitScaleWord (high t) (1+b) t)[i.val] + (bitScaleWord (high t) b (t+1))[i.val]

private theorem affine_choose (t : ℕ) {b : Wire} (hb : Affine b) :
    GF2Core.AffineW (choose t b) := by
  intro i hi
  simp only [choose, Vector.getElem_ofFn]
  exact affine_add (affine_bitScaleWord _ (affine_add (affine_const 1) hb) _ i hi)
    (affine_bitScaleWord _ hb _ i hi)

private theorem reads_choose (t : ℕ) {m : ℕ} {b : Wire} (hb : Reads m b) :
    ReadsW m (choose t b) := by
  intro i hi
  simp only [choose, Vector.getElem_ofFn]
  exact (reads_bitScaleWord _ ((Reads.const m 1).add hb) _ i hi).add (reads_bitScaleWord _ hb _ i hi)

private theorem bit_eval (e : Environment K) (d : Bool) (a : Wire) :
    Expression.eval e (if d then a else 0) = if d then a.eval e else 0 := by
  cases d <;> simp [Expression.eval]

private theorem choose_val (e : Environment K) (t : ℕ) (b : Wire) :
    wordVal e (choose t b) = t + (b.eval e).val := by
  have ht : t+1 < 2^high t := Nat.lt_log2_self
  have h : wordVal e (choose t b) = wordVal e (bitScaleWord (high t) 1 (t + (b.eval e).val)) := by
    apply congrArg toNat
    ext i hi
    simp only [choose, bitScaleWord, Vector.getElem_ofFn]
    rcases f2_cases (b.eval e) with hb | hb <;>
      simp [bit_eval, Expression.eval, hb, show (1 : K).val = 1 from rfl,
        show (1 : K) + 1 = 0 by decide]
  have hl : t + (b.eval e).val < 2^high t := by have := f2_val_lt (b.eval e); omega
  rw [h, wordVal_bitScaleWord, Nat.mod_eq_of_lt hl]
  exact one_mul _

def size (N k c : ℕ) := k+(N-k)+high (c / 2^(N-k))

/-- Add a constant word with zero carry-in, omitting the affine first
    full-adder constraint: bit zero's carry is a constant or the input bit. -/
def addConst : {n : ℕ} → Word n → (v : ℕ) → Circuit K (Word n × Wire)
  | 0, _, _ => pure (#v[], (0 : Wire))
  | 1, a, v => pure (#v[a[0] + constBit (v.testBit 0)],
      (if v.testBit 0 then a[0] else (0 : Wire)))
  | n + 2, a, v => do
    let (lo, c) ← addConst (vpop a) v
    let (hi, cout) ← fullAdder a[n + 1] (constBit (v.testBit (n + 1))) c
    return (lo.push hi, cout)

theorem addConst_cost : ∀ {n : ℕ} (a : Word n) (v : ℕ),
    CostIs (addConst a v) ⟨n - 1, n - 1⟩
  | 0, _, _ => CostIs.pure _
  | 1, _, _ => CostIs.pure _
  | n + 2, a, v =>
    costIs_eq
      (CostIs.bind (addConst_cost (vpop a) v) fun r =>
       CostIs.bind (fullAdder_cost a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun _ =>
         CostIs.pure _)
      (by
        change (⟨n + 1 - 1, n + 1 - 1⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) =
          ⟨n + 2 - 1, n + 2 - 1⟩
        congr 1 <;> omega)

theorem addConst_elab : ∀ {n : ℕ} (a : Word n) (v : ℕ), ElabSpec (addConst a v) (n - 1)
  | 0, _, _ => ElabSpec.pure _
  | 1, _, _ => ElabSpec.pure _
  | n + 2, a, v =>
    ElabSpec.eq
      (ElabSpec.bind (addConst_elab (vpop a) v) fun r =>
       ElabSpec.bind (fullAdder_elab a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun _ =>
         ElabSpec.pure _)
      (by omega)

private theorem affine_constBit (b : Bool) : Affine (constBit b) := by
  cases b <;> exact affine_const _

private theorem reads_constBit (k : ℕ) (b : Bool) : Reads k (constBit b) := by
  cases b <;> exact Reads.const _ _

private theorem constBit_eq (b : Bool) : constBit b = if b then (1 : Wire) else 0 := rfl

theorem addConst_checked {aff : Prop} :
    ∀ {n : ℕ} (a : Word n) (v : ℕ), (aff → GF2Core.AffineW a) →
      Checked aff (addConst a v) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, _, _ => Checked.pure _ fun _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), affine_const 0⟩
  | 1, a, v, ha => Checked.pure _ fun h => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact affine_add (ha h 0 (by decide)) (affine_constBit _)
      · by_cases hb : v.testBit 0 = true
        · simp only [if_pos hb]; exact ha h 0 (by decide)
        · simp only [if_neg hb]; exact affine_const 0
  | n + 2, a, v, ha =>
    Checked.bind (addConst_checked (vpop a) v
      (fun h i hi => by simpa using ha h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (fullAdder_checked a[n + 1] (constBit (v.testBit (n + 1))) r.2
      (fun h => ha h (n + 1) (by omega))
      (fun _ => affine_constBit _) (fun h => (hr h).2)) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r2.2) fun h => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1
      · exact (hr2 h).2

theorem addConst_safe {k : ℕ} :
    ∀ {n : ℕ} (a : Word n) (v : ℕ), ReadsW k a →
      Safe k (addConst a v) (fun m r => ReadsW m r.1 ∧ Reads m r.2)
  | 0, _, _, _ => Safe.pure _ fun _ _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), Reads.const _ 0⟩
  | 1, a, v, ha => Safe.pure _ fun m hm => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact ((ha 0 (by decide)).mono hm).add (reads_constBit m _)
      · by_cases hb : v.testBit 0 = true
        · simp only [if_pos hb]; simpa using (ha 0 (by decide)).mono hm
        · simp only [if_neg hb]; exact Reads.const m 0
  | n + 2, a, v, ha =>
    Safe.bind (addConst_safe (vpop a) v
      (fun i hi => by simpa using ha i (Nat.lt_succ_of_lt hi))) fun _ hm1 r hr =>
    Safe.bind (fullAdder_safe a[n + 1] (constBit (v.testBit (n + 1))) r.2
      ((ha (n + 1) (by omega)).mono hm1) (reads_constBit _ _) hr.2) fun _ hm2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r2.2) fun _ hm3 => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]
          exact (hr.1 i him).mono (le_trans hm2 hm3)
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2.1.mono hm3)
      · exact hr2.2.mono hm3

private theorem constBit_val (env : Environment K) (v i : ℕ) :
    ((constBit (v.testBit i)).eval env).val = if v.testBit i then 1 else 0 := by
  cases v.testBit i <;> simp [constBit, Expression.eval, show (1 : K).val = 1 by decide]

private theorem wordVal_constWord_succ (env : Environment K) (m v : ℕ) :
    wordVal env (constWord (m + 1) v) =
      wordVal env (constWord m v) + 2 ^ m * (if v.testBit m then 1 else 0) := by
  rw [wordVal_pop env (constWord (m + 1) v)]
  have hpop : wordVal env (constWord (m + 1) v).pop = wordVal env (constWord m v) := by
    apply congrArg (wordVal env)
    ext i hi
    simp [constWord]
  rw [hpop]
  congr 1
  simp only [constWord, Vector.getElem_ofFn, constBit_val]

private theorem addConst_step_eq {W C wr c A B r21 r22 Bpow : ℕ}
    (hih : W + C = wr + Bpow * c)
    (hfa : A + B + c = r21 + 2 * r22) :
    W + Bpow * A + (C + Bpow * B) = wr + Bpow * r21 + (Bpow * 2) * r22 := by
  calc W + Bpow * A + (C + Bpow * B) = (W + C) + Bpow * (A + B) := by ring
    _ = (wr + Bpow * c) + Bpow * (A + B) := by rw [hih]
    _ = wr + Bpow * (A + B + c) := by ring
    _ = wr + Bpow * (r21 + 2 * r22) := by rw [hfa]
    _ = wr + Bpow * r21 + (Bpow * 2) * r22 := by ring

private theorem add_const_bit (a : K) (b : Bool) :
    a.val + (if b then 1 else 0) =
      (a + (if b then (1 : K) else 0)).val + 2 * ((if b then a else 0).val) := by
  have hlt := f2_val_lt a
  cases b
  · simp [show (0 : K).val = 0 by decide]
  · have hnot : (a + 1).val = 1 - a.val := by
      rw [add_comm]; exact f2_not_val a
    rw [if_pos rfl, if_pos rfl, hnot]
    simp [show (1 : K).val = 1 by decide]
    omega

theorem addConst_sound (env : Environment K) :
    ∀ {n : ℕ} (a : Word n) (v : ℕ),
      soundJudge env (addConst a v) (fun r =>
        wordVal env a + wordVal env (constWord n v) =
          wordVal env r.1 + 2 ^ n * (r.2.eval env).val)
  | 0, a, v => soundJudge.pure _ (by
      have h0 : ((0 : Wire).eval env).val = 0 := rfl
      simp [wordVal_zero_n, h0])
  | 1, a, v => soundJudge.pure _ (by
      have hcv : wordVal env (constWord 1 v) = if v.testBit 0 then 1 else 0 := by
        have h := wordVal_constWord_succ env 0 v
        simpa [wordVal_zero_n] using h
      rw [hcv]
      have hw : wordVal env a = (a[0].eval env).val := by
        have hx := wordVal_pop env a
        have hzero : wordVal env a.pop = 0 := wordVal_zero_n env _
        rw [hx, hzero]; simp
      rw [hw]
      have hbits := add_const_bit (a[0].eval env) (v.testBit 0)
      simp only [pow_one]
      -- goal uses #v[...] wordVal and if carry
      have hvec : wordVal env (#v[a[0] + constBit (v.testBit 0)]) =
          (a[0].eval env + (if v.testBit 0 then (1 : K) else 0)).val := by
        simp [wordVal, toNat, wordAt, bitAt, constBit, Expression.eval]
        split_ifs <;> simp [Expression.eval]
      rw [hvec]
      have hcarry : ((if v.testBit 0 then a[0] else (0 : Wire)).eval env).val =
          (if v.testBit 0 then (a[0].eval env) else (0 : K)).val := by
        split_ifs <;> rfl
      rw [hcarry]
      simpa using hbits)
  | n + 2, a, v =>
    soundJudge.bind (addConst_sound env (vpop a) v) fun r hr =>
    soundJudge.bind (fullAdder_sound env a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun r2 hr2 =>
    soundJudge.pure _ (by
      have hpop := wordVal_pop env a
      have hcw := wordVal_constWord_succ env (n + 1) v
      have hfa : (a[n + 1].eval env).val +
          ((constBit (v.testBit (n + 1))).eval env).val + (r.2.eval env).val =
          (r2.1.eval env).val + 2 * (r2.2.eval env).val := hr2
      have hcv : ((constBit (v.testBit (n + 1))).eval env).val =
          if v.testBit (n + 1) then 1 else 0 := constBit_val env v (n + 1)
      rw [hcw, wordVal_push, hpop]
      exact addConst_step_eq hr (by simpa [hcv] using hfa))

theorem addConst_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a : Word n) (v : ℕ),
      completeJudge env (addConst a v) (fun r =>
        wordVal env.toEnvironment a + wordVal env.toEnvironment (constWord n v) =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val)
  | 0, a, v => completeJudge.pure _ (by
      have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
      simp [wordVal_zero_n, h0])
  | 1, a, v => completeJudge.pure _ (by
      have hcv : wordVal env.toEnvironment (constWord 1 v) = if v.testBit 0 then 1 else 0 := by
        have h := wordVal_constWord_succ env.toEnvironment 0 v
        simpa [wordVal_zero_n] using h
      rw [hcv]
      have hw : wordVal env.toEnvironment a = (a[0].eval env.toEnvironment).val := by
        have hx := wordVal_pop env.toEnvironment a
        have hzero : wordVal env.toEnvironment a.pop = 0 := wordVal_zero_n env.toEnvironment _
        rw [hx, hzero]; simp
      rw [hw]
      have hbits := add_const_bit (a[0].eval env.toEnvironment) (v.testBit 0)
      simp only [pow_one]
      have hvec : wordVal env.toEnvironment (#v[a[0] + constBit (v.testBit 0)]) =
          (a[0].eval env.toEnvironment + (if v.testBit 0 then (1 : K) else 0)).val := by
        simp [wordVal, toNat, wordAt, bitAt, constBit, Expression.eval]
        split_ifs <;> simp [Expression.eval]
      rw [hvec]
      have hcarry : ((if v.testBit 0 then a[0] else (0 : Wire)).eval env.toEnvironment).val =
          (if v.testBit 0 then (a[0].eval env.toEnvironment) else (0 : K)).val := by
        split_ifs <;> rfl
      rw [hcarry]
      simpa using hbits)
  | n + 2, a, v =>
    completeJudge.bind (addConst_complete env (vpop a) v) fun r hr =>
    completeJudge.bind (fullAdder_complete env a[n + 1] (constBit (v.testBit (n + 1))) r.2) fun r2 hr2 =>
    completeJudge.pure _ (by
      have hpop := wordVal_pop env.toEnvironment a
      have hcw := wordVal_constWord_succ env.toEnvironment (n + 1) v
      have hfa : (a[n + 1].eval env.toEnvironment).val +
          ((constBit (v.testBit (n + 1))).eval env.toEnvironment).val +
          (r.2.eval env.toEnvironment).val =
          (r2.1.eval env.toEnvironment).val + 2 * (r2.2.eval env.toEnvironment).val := hr2
      have hcv : ((constBit (v.testBit (n + 1))).eval env.toEnvironment).val =
          if v.testBit (n + 1) then 1 else 0 := constBit_val env.toEnvironment v (n + 1)
      rw [hcw, wordVal_push, hpop]
      exact addConst_step_eq hr (by simpa [hcv] using hfa))

def inject {N : ℕ} (k c : ℕ) (x : Word N) : Circuit K (Word (size N k c)) := do
  let r ← addConst (sliceWord k (N-k) x) c
  return ((sliceWord 0 k x ++ r.1) ++ choose (c / 2^(N-k)) r.2)

theorem inject_cost {N : ℕ} (k c : ℕ) (x : Word N) :
    CostIs (inject k c x) ⟨N-k-1,N-k-1⟩ :=
  costIs_eq (CostIs.bind (addConst_cost _ _) fun _ => CostIs.pure _)
    (by change (⟨N - k - 1, N - k - 1⟩ : Count) + Count.zero = ⟨N - k - 1, N - k - 1⟩; rfl)

theorem inject_elab {N : ℕ} (k c : ℕ) (x : Word N) :
    ElabSpec (inject k c x) (N-k-1) :=
  (ElabSpec.bind (addConst_elab _ _) fun _ => ElabSpec.pure _).eq (by omega)

theorem inject_checked {aff : Prop} {N : ℕ} {x : Word N} (k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (inject k c x) GF2Core.AffineW := by
  unfold inject
  refine Checked.bind (addConst_checked _ _ (fun h => affine_sliceWord _ _ (hx h))) fun r hr =>
      Checked.pure _ fun h => tap_aff_append (tap_aff_append (affine_sliceWord _ _ (hx h)) (hr h).1)
        (affine_choose _ (hr h).2)

theorem inject_safe {N m : ℕ} {x : Word N} (k c : ℕ) (hx : ReadsW m x) :
    Safe m (inject k c x) (fun n u => ReadsW n u) := by
  unfold inject
  refine Safe.bind (addConst_safe _ _ (reads_sliceWord _ _ hx)) fun _ h r hr =>
      Safe.pure _ fun _ h' => (tap_read_append (tap_read_append (reads_sliceWord _ _ (hx.mono h)) hr.1)
        (reads_choose _ hr.2)).mono h'

private theorem inject_val (e : Environment K) {N : ℕ} (k c : ℕ) (x : Word N)
    (r : Word (N-k) × Wire)
    (hr : wordVal e (sliceWord k (N-k) x) + wordVal e (constWord (N-k) c) + ((0:Wire).eval e).val =
      wordVal e r.1 + 2^(N-k)*(r.2.eval e).val) :
    wordVal e ((sliceWord 0 k x ++ r.1) ++ choose (c / 2^(N-k)) r.2) =
      wordVal e x + 2^k*c := by
  have hx := tap_extend e x (show N ≤ k+(N-k) by omega)
  rw [← tap_join, wordVal_append] at hx
  rw [wordVal_constWord, show ((0:Wire).eval e).val = 0 from rfl, add_zero] at hr
  rw [wordVal_append, wordVal_append, choose_val, pow_add]
  linear_combination hx - 2^k * hr + 2^k * (Nat.mod_add_div c (2^(N-k)))

theorem inject_sound (e : Environment K) {N : ℕ} (k c : ℕ) (x : Word N) :
    soundJudge e (inject k c x) (fun u => wordVal e u = wordVal e x + 2^k*c) := by
  unfold inject
  exact soundJudge.bind (addConst_sound e _ _) fun r hr =>
    soundJudge.pure _ (inject_val e k c x r hr)

theorem inject_complete (e : ProverEnvironment K) {N : ℕ} (k c : ℕ) (x : Word N) :
    completeJudge e (inject k c x) (fun u => wordVal e.toEnvironment u =
      wordVal e.toEnvironment x + 2^k*c) := by
  unfold inject
  exact completeJudge.bind (addConst_complete e _ _) fun r hr =>
    completeJudge.pure _ (inject_val e.toEnvironment k c x r hr)

/- The cyclic adder folds without bias. A normal complemented-high adder
   with input carry one subtracts exactly one modulo the Fermat factor. -/
def halves {w : ℕ} (s : Word (2*w)) : Circuit K (Word w × Word (w+1)) := do
  let lo := sliceWord 0 w s
  let hi := sliceWord w w s
  let m ← cyclicMers lo hi
  let f ← rippleAddCin lo (notWord hi) 1
  return (m, f.1.push f.2)

theorem halves_cost {w : ℕ} (s : Word (2*w)) : CostIs (halves s) ⟨w+w,w+w⟩ := by
  unfold halves
  exact costIs_eq (CostIs.bind (cyclicMers_cost _ _) fun _ =>
    CostIs.bind (rippleAddCin_cost _ _ _) fun _ => CostIs.pure _) rfl

theorem halves_elab {w : ℕ} (s : Word (2*w)) : ElabSpec (halves s) (w+w) := by
  unfold halves
  exact ElabSpec.bind (cyclicMers_elab _ _) fun _ =>
    ElabSpec.bind (rippleAddCin_elab _ _ _) fun _ => ElabSpec.pure _

theorem halves_checked {aff : Prop} {w : ℕ} {s : Word (2*w)} (hs : aff → GF2Core.AffineW s) :
    Checked aff (halves s) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold halves
  refine Checked.bind (cyclicMers_checked _ _ (fun h => affine_sliceWord _ _ (hs h))
    (fun h => affine_sliceWord _ _ (hs h))) fun _ hm =>
    Checked.bind (rippleAddCin_checked _ _ _ (fun h => affine_sliceWord _ _ (hs h))
      (fun h => affine_notWord (affine_sliceWord _ _ (hs h))) (fun _ => affine_const 1)) fun r hr =>
    Checked.pure _ fun h => ⟨hm h, fun i hi => ?_⟩
  rw [Vector.getElem_push]; split_ifs with hlt
  · exact (hr h).1 i hlt
  · exact (hr h).2

theorem halves_safe {n w : ℕ} {s : Word (2*w)} (hs : ReadsW n s) :
    Safe n (halves s) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold halves
  refine Safe.bind (cyclicMers_safe _ _ (reads_sliceWord _ _ hs)
    (reads_sliceWord _ _ hs)) fun _ h _ hm =>
    Safe.bind (rippleAddCin_safe _ _ _ (reads_sliceWord _ _ (hs.mono h))
      (reads_notWord (reads_sliceWord _ _ (hs.mono h))) (Reads.const _ 1)) fun _ h' f hf =>
    Safe.pure _ fun _ h'' => ⟨hm.mono (h'.trans h''), fun i hi => ?_⟩
  rw [Vector.getElem_push]; split_ifs with hlt
  · exact (hf.1 i hlt).mono h''
  · exact hf.2.mono h''

def Halved (e : Environment K) {w : ℕ} (z : ℤ) (r : Word w × Word (w+1)) : Prop :=
  (wordVal e r.1 : ℤ) ≡ z [ZMOD (modVal .mers w : ℤ)] ∧
  (wordVal e r.2 : ℤ) ≡ z - 1 [ZMOD (modVal .ferm w : ℤ)]

private theorem halves_val (e : Environment K) {w : ℕ} (s : Word (2*w)) (z : ℤ)
    (hz : (wordVal e s : ℤ) ≡ z [ZMOD (modVal .mers (2*w) : ℤ)])
    (m : Word w) (f : Word w × Wire)
    (hm : (wordVal e m : ℤ) ≡ (wordVal e (sliceWord 0 w s) : ℤ) + wordVal e (sliceWord w w s)
      [ZMOD (modVal .mers w : ℤ)])
    (hf : wordVal e (sliceWord 0 w s) + wordVal e (notWord (sliceWord w w s)) + ((1:Wire).eval e).val =
      wordVal e f.1 + 2^w * (f.2.eval e).val) :
    Halved e z (m, f.1.push f.2) := by
  have hs := wordVal_split2w e s
  have hd : (modVal .mers (2*w) : ℤ) = (modVal .mers w : ℤ) * (modVal .ferm w : ℤ) := by
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow (2*w) 2 (by decide)),
      Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    push_cast
    rw [show 2*w = w+w by omega, pow_add]
    ring
  have hn := wordVal_notWord e (sliceWord w w s)
  constructor
  · refine hm.trans (Int.ModEq.trans ?_ (hz.of_dvd (show (modVal .mers w : ℤ) ∣ _ from ⟨_, hd⟩)))
    rw [Int.modEq_iff_dvd]
    refine ⟨(wordVal e (sliceWord w w s) : ℤ), ?_⟩
    simp only [modVal, Nat.cast_sub (Nat.one_le_pow w 2 (by decide))]
    zify at hs
    push_cast
    linear_combination hs
  · have hz' := hz.of_dvd (show (modVal .ferm w : ℤ) ∣ _ from ⟨_, hd.trans (mul_comm _ _)⟩)
    refine Int.ModEq.trans ?_ (hz'.sub (Int.ModEq.refl 1))
    rw [Int.modEq_iff_dvd, wordVal_push]
    refine ⟨(wordVal e (sliceWord w w s) : ℤ) - 1, ?_⟩
    rw [show ((1:Wire).eval e).val = 1 from rfl] at hf
    simp only [modVal]
    zify at hf hs hn
    push_cast
    linear_combination hs + hf - hn

theorem halves_sound (e : Environment K) {w : ℕ} (hw : 1 ≤ w) (s : Word (2*w)) (z : ℤ)
    (hz : (wordVal e s : ℤ) ≡ z [ZMOD (modVal .mers (2*w) : ℤ)]) :
    soundJudge e (halves s) (Halved e z) := by
  unfold halves
  exact soundJudge.bind (cyclicMers_sound e hw _ _) fun m hm =>
    soundJudge.bind (rippleAddCin_sound e _ _ _) fun f hf =>
    soundJudge.pure _ (halves_val e s z hz m f hm hf)

theorem halves_complete (e : ProverEnvironment K) {w : ℕ} (hw : 1 ≤ w) (s : Word (2*w)) (z : ℤ)
    (hz : (wordVal e.toEnvironment s : ℤ) ≡ z [ZMOD (modVal .mers (2*w) : ℤ)]) :
    completeJudge e (halves s) (Halved e.toEnvironment z) := by
  unfold halves
  exact completeJudge.bind (cyclicMers_complete e hw _ _) fun m hm =>
    completeJudge.bind (rippleAddCin_complete e _ _ _) fun f hf =>
    completeJudge.pure _ (halves_val e.toEnvironment s z hz m f hm hf)

def reduce {N : ℕ} (w k c : ℕ) (x : Word N) : Circuit K (Word w) := do
  let y ← inject k c x
  let s ← wallaceMod .mers (splitChunks w y)
  let a ← cyclicMers s.1 s.2
  return id a

def reduceElab (w k c N : ℕ) :=
  (N-k) - 1 + ((numChunks (size N k c) w - 2) * w + w)

private theorem chunks_cost {N : ℕ} (w : ℕ) (x : Word N) :
    CostIs (wallaceMod .mers (splitChunks w x))
      ⟨(numChunks N w - 2)*w,(numChunks N w - 2)*w⟩ := by
  exact costIs_eq (wallaceMod_cost .mers _) (by rw [splitChunks_length])

private theorem chunks_elab {N : ℕ} (w : ℕ) (x : Word N) :
    ElabSpec (wallaceMod .mers (splitChunks w x)) ((numChunks N w - 2)*w) := by
  exact ElabSpec.eq (wallaceMod_elab .mers _) (by rw [splitChunks_length])

theorem reduce_cost {N : ℕ} (w k c : ℕ) (x : Word N) :
    CostIs (reduce w k c x) ⟨reduceElab w k c N, reduceElab w k c N⟩ := by
  unfold reduce
  refine costIs_eq (CostIs.bind (inject_cost k c x) fun _ =>
    CostIs.bind (chunks_cost w _) fun _ =>
    CostIs.bind (cyclicMers_cost _ _) fun _ => CostIs.pure _) rfl

theorem reduce_elab {N : ℕ} (w k c : ℕ) (x : Word N) :
    ElabSpec (reduce w k c x) (reduceElab w k c N) := by
  unfold reduce
  refine ElabSpec.eq (ElabSpec.bind (inject_elab k c x) fun _ =>
    ElabSpec.bind (chunks_elab w _) fun _ =>
    ElabSpec.bind (cyclicMers_elab _ _) fun _ => ElabSpec.pure _) rfl

theorem reduce_checked {aff : Prop} {N : ℕ} {x : Word N} (w k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (reduce w k c x) GF2Core.AffineW := by
  unfold reduce
  refine Checked.bind (inject_checked k c hx) fun y hy =>
    Checked.bind (wallaceMod_checked .mers _ fun h => affine_splitChunks _ (hy h)) fun s hs =>
    Checked.bind (cyclicMers_checked _ _ (fun h => (hs h).1) (fun h => (hs h).2)) fun _ ha =>
    Checked.pure _ ha

theorem reduce_safe {m N : ℕ} {x : Word N} (w k c : ℕ) (hx : ReadsW m x) :
    Safe m (reduce w k c x) (fun n r => ReadsW n r) := by
  unfold reduce
  refine Safe.bind (inject_safe k c hx) fun _ _ y hy =>
    Safe.bind (wallaceMod_safe .mers _ (reads_splitChunks _ hy)) fun _ _ s hs =>
    Safe.bind (cyclicMers_safe _ _ hs.1 hs.2) fun _ _ _ ha =>
    Safe.pure _ fun _ h => ha.mono h

private theorem reduce_val (e : Environment K) {N w : ℕ} (hw : 1 ≤ w) (y : Word N)
    (s : Word w × Word w)
    (hs : (wordVal e s.1 : ℤ) + wordVal e s.2 ≡ listWordSum e (splitChunks w y) +
        ((((splitChunks w y).length - 2) * csaBias .mers : ℕ) : ℤ) [ZMOD (modVal .mers w : ℤ)]) :
    (wordVal e s.1 : ℤ) + wordVal e s.2 ≡ wordVal e y [ZMOD (modVal .mers w : ℤ)] := by
  simp only [csaBias, mul_zero, Nat.cast_zero, add_zero] at hs
  have h := weightedChunkSum_mod_mers e (w := w) hw (splitChunks w y)
  rw [weightedChunkSum_splitChunks e w hw y] at h
  exact hs.trans h.symm

def delta (k c : ℕ) : ℤ := (2:ℤ)^k * c

theorem reduce_sound (e : Environment K) {N : ℕ} (w k c : ℕ) (hw : 1 ≤ w) (x : Word N) :
    soundJudge e (reduce w k c x) (fun a =>
      (wordVal e a : ℤ) ≡ (wordVal e x : ℤ) + delta k c [ZMOD (modVal .mers w : ℤ)]) := by
  unfold reduce
  refine soundJudge.bind (inject_sound e k c x) fun y hy =>
    soundJudge.bind (wallaceMod_sound .mers e hw _) fun s hs => ?_
  have h := reduce_val e hw y s hs
  rw [hy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact soundJudge.bind (cyclicMers_sound e hw _ _) fun a ha =>
    soundJudge.pure _ (ha.trans h)

theorem reduce_complete (e : ProverEnvironment K) {N : ℕ} (w k c : ℕ) (hw : 1 ≤ w) (x : Word N) :
    completeJudge e (reduce w k c x) (fun a =>
      (wordVal e.toEnvironment a : ℤ) ≡ (wordVal e.toEnvironment x : ℤ) + delta k c
        [ZMOD (modVal .mers w : ℤ)]) := by
  unfold reduce
  refine completeJudge.bind (inject_complete e k c x) fun y hy =>
    completeJudge.bind (wallaceMod_complete .mers e hw _) fun s hs => ?_
  have h := reduce_val e.toEnvironment hw y s hs
  rw [hy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact completeJudge.bind (cyclicMers_complete e hw _ _) fun a ha =>
    completeJudge.pure _ (ha.trans h)

/-- The offset leaves the Mersenne coordinate unchanged and becomes exactly
    one in every Fermat coordinate. Use the same property for both folds. -/
def Bias (w k c : ℕ) := (delta k c ≡ 0 [ZMOD (modVal .mers w : ℤ)]) ∧
    (delta k c ≡ 1 [ZMOD (modVal .ferm w : ℤ)])

instance (w k c : ℕ) : Decidable (Bias w k c) := by unfold Bias; infer_instance

private theorem remove_m {w k c : ℕ} {v z : ℤ} (h : Bias w k c)
    (hv : v ≡ z + delta k c [ZMOD (modVal .mers w : ℤ)]) :
    v ≡ z [ZMOD (modVal .mers w : ℤ)] := by
  simpa using hv.trans (h.1.add_left z)

private theorem remove_f {w k c : ℕ} {v z : ℤ} (h : delta k c ≡ 1 [ZMOD (modVal .ferm w : ℤ)])
    (hv : v ≡ z + delta k c - 1 [ZMOD (modVal .ferm w : ℤ)]) :
    v ≡ z [ZMOD (modVal .ferm w : ℤ)] := by
  simpa using hv.trans ((h.add_left z).sub (Int.ModEq.refl 1))

def pair {N : ℕ} (w k c : ℕ) (x : Word N) : Circuit K (Word w × Word (w+1)) := do
  let a ← reduce (2*w) k c x
  let b ← halves a
  return id b

def triple {N : ℕ} (w k c : ℕ) (x : Word N) :
    Circuit K ((Word w × Word (w+1)) × Word (2*w+1)) := do
  let a ← reduce (2*(2*w)) k c x
  let b ← halves a
  let d ← halves b.1
  return (d,b.2)

def pairElab (w k c N : ℕ) := reduceElab (2*w) k c N + (w+w)
def tripleElab (w k c N : ℕ) := reduceElab (2*(2*w)) k c N + ((2*w+2*w)+(w+w))
def pairCost (w k c N : ℕ) : Count := ⟨pairElab w k c N, pairElab w k c N⟩
def tripleCost (w k c N : ℕ) : Count := ⟨tripleElab w k c N, tripleElab w k c N⟩

theorem pair_cost {N : ℕ} (w k c : ℕ) (x : Word N) :
    CostIs (pair w k c x) (pairCost w k c N) := by
  unfold pair
  exact costIs_eq (CostIs.bind (reduce_cost _ _ _ _) fun _ =>
    CostIs.bind (halves_cost _) fun _ => CostIs.pure _) rfl

theorem pair_elab {N : ℕ} (w k c : ℕ) (x : Word N) :
    ElabSpec (pair w k c x) (pairElab w k c N) := by
  unfold pair
  refine ElabSpec.eq (ElabSpec.bind (reduce_elab _ _ _ _) fun _ =>
    ElabSpec.bind (halves_elab _) fun _ => ElabSpec.pure _) rfl

theorem triple_cost {N : ℕ} (w k c : ℕ) (x : Word N) :
    CostIs (triple w k c x) (tripleCost w k c N) := by
  unfold triple
  exact costIs_eq (CostIs.bind (reduce_cost _ _ _ _) fun _ =>
    CostIs.bind (halves_cost _) fun _ =>
    CostIs.bind (halves_cost _) fun _ => CostIs.pure _) rfl

theorem triple_elab {N : ℕ} (w k c : ℕ) (x : Word N) :
    ElabSpec (triple w k c x) (tripleElab w k c N) := by
  unfold triple
  refine ElabSpec.eq (ElabSpec.bind (reduce_elab _ _ _ _) fun _ =>
    ElabSpec.bind (halves_elab _) fun _ =>
    ElabSpec.bind (halves_elab _) fun _ => ElabSpec.pure _) rfl

theorem pair_checked {aff : Prop} {N : ℕ} {x : Word N} (w k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (pair w k c x) (fun r => GF2Core.AffineW r.1 ∧ GF2Core.AffineW r.2) := by
  unfold pair
  exact Checked.bind (reduce_checked _ _ _ hx) fun _ ha =>
    Checked.bind (halves_checked ha) fun _ hb => Checked.pure _ hb

theorem triple_checked {aff : Prop} {N : ℕ} {x : Word N} (w k c : ℕ)
    (hx : aff → GF2Core.AffineW x) :
    Checked aff (triple w k c x) (fun r =>
      GF2Core.AffineW r.1.1 ∧ GF2Core.AffineW r.1.2 ∧ GF2Core.AffineW r.2) := by
  unfold triple
  exact Checked.bind (reduce_checked _ _ _ hx) fun _ ha =>
    Checked.bind (halves_checked ha) fun _ hb =>
    Checked.bind (halves_checked (fun h => (hb h).1)) fun _ hd =>
    Checked.pure _ fun h => ⟨(hd h).1, (hd h).2, (hb h).2⟩

theorem pair_safe {n N : ℕ} {x : Word N} (w k c : ℕ) (hx : ReadsW n x) :
    Safe n (pair w k c x) (fun m r => ReadsW m r.1 ∧ ReadsW m r.2) := by
  unfold pair
  exact Safe.bind (reduce_safe _ _ _ hx) fun _ _ _ ha =>
    Safe.bind (halves_safe ha) fun _ _ _ hb =>
    Safe.pure _ fun _ h => ⟨hb.1.mono h,hb.2.mono h⟩

theorem triple_safe {n N : ℕ} {x : Word N} (w k c : ℕ) (hx : ReadsW n x) :
    Safe n (triple w k c x) (fun m r => ReadsW m r.1.1 ∧ ReadsW m r.1.2 ∧ ReadsW m r.2) := by
  unfold triple
  exact Safe.bind (reduce_safe _ _ _ hx) fun _ _ _ ha =>
    Safe.bind (halves_safe ha) fun _ _ _ hb =>
    Safe.bind (halves_safe hb.1) fun _ h' _ hd =>
    Safe.pure _ fun _ h => ⟨hd.1.mono h,hd.2.mono h,hb.2.mono (h'.trans h)⟩

theorem pair_sound (e : Environment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) :
    soundJudge e (pair w k c x) (fun r =>
      (wordVal e r.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pair
  refine soundJudge.bind (reduce_sound e (2*w) k c (by omega) x) fun a ha =>
    soundJudge.bind (halves_sound e hw a _ ha) fun b hb =>
    soundJudge.pure _ ?_
  exact ⟨remove_m hd hb.1, remove_f hd.2 hb.2⟩

theorem triple_sound (e : Environment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) (hg : delta k c ≡ 1 [ZMOD (modVal .ferm (2*w) : ℤ)]) :
    soundJudge e (triple w k c x) (fun r =>
      (wordVal e r.1.1 : ℤ) ≡ wordVal e x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e r.1.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm w : ℤ)] ∧
      (wordVal e r.2 : ℤ) ≡ wordVal e x [ZMOD (modVal .ferm (2*w) : ℤ)]) := by
  unfold triple
  refine soundJudge.bind (reduce_sound e (2*(2*w)) k c (by omega) x) fun a ha =>
    soundJudge.bind (halves_sound e (show 1 ≤ 2*w by omega) a _ ha) fun b hb =>
    soundJudge.bind (halves_sound e hw b.1 _ hb.1) fun d hd' =>
    soundJudge.pure _ ?_
  exact ⟨remove_m hd hd'.1, remove_f hd.2 hd'.2, remove_f hg hb.2⟩

theorem pair_complete (e : ProverEnvironment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) :
    completeJudge e (pair w k c x) (fun r =>
      (wordVal e.toEnvironment r.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)]) := by
  unfold pair
  refine completeJudge.bind (reduce_complete e (2*w) k c (by omega) x) fun a ha =>
    completeJudge.bind (halves_complete e hw a _ ha) fun b hb =>
    completeJudge.pure _ ?_
  exact ⟨remove_m hd hb.1, remove_f hd.2 hb.2⟩

theorem triple_complete (e : ProverEnvironment K) {N : ℕ} (w k c : ℕ) (x : Word N)
    (hw : 1 ≤ w) (hd : Bias w k c) (hg : delta k c ≡ 1 [ZMOD (modVal .ferm (2*w) : ℤ)]) :
    completeJudge e (triple w k c x) (fun r =>
      (wordVal e.toEnvironment r.1.1 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .mers w : ℤ)] ∧
      (wordVal e.toEnvironment r.1.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm w : ℤ)] ∧
      (wordVal e.toEnvironment r.2 : ℤ) ≡ wordVal e.toEnvironment x [ZMOD (modVal .ferm (2*w) : ℤ)]) := by
  unfold triple
  refine completeJudge.bind (reduce_complete e (2*(2*w)) k c (by omega) x) fun a ha =>
    completeJudge.bind (halves_complete e (show 1 ≤ 2*w by omega) a _ ha) fun b hb =>
    completeJudge.bind (halves_complete e hw b.1 _ hb.1) fun d hd' =>
    completeJudge.pure _ ?_
  exact ⟨remove_m hd hd'.1, remove_f hd.2 hd'.2, remove_f hg hb.2⟩

end Pad
end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
