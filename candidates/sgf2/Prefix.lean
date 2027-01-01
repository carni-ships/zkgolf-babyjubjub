import Challenge.Specs.BabyJubJub
import Challenge.Utils.CostR1CS
import Challenge.Utils.F2Bits
import Challenge.Utils.WitgenIR
import Clean.Circuit
import Clean.Circuit.Loops
import Mathlib.Tactic.LinearCombination
import Solution.BabyJubJubScalarMulGF2.ReverseTargets

/-!
A single partial increment transports a +1 bias to several Mersenne
reductions. A carry at position t is reinserted at t+d, where d is a
multiple of the relevant period. None of the high input bits is discarded.
-/

namespace Solution.BabyJubJubScalarMulGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulGF2.GF2Core
open Solution.BabyJubJubScalarMulGF2.GF2Arith
open Solution.BabyJubJubScalarMulGF2.GF2RnsMod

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

private def tapWord {N t : ℕ} (d : ℕ) (x : Word N) (lo : Word t) (carry : Wire) :
    Word (t+d+1) := (lo ++ sliceWord t d x).push carry

private theorem tap_aff {N t : ℕ} (d : ℕ) {x : Word N} {lo : Word t} {carry : Wire}
    (hx : GF2Core.AffineW x) (hl : GF2Core.AffineW lo) (hc : Affine carry) :
    GF2Core.AffineW (tapWord d x lo carry) := by
  intro i hi
  rw [tapWord, Vector.getElem_push]; split_ifs with hi'
  · exact tap_aff_append hl (affine_sliceWord t d hx) i hi'
  · exact hc

private theorem tap_read {k N t : ℕ} (d : ℕ) {x : Word N} {lo : Word t} {carry : Wire}
    (hx : ReadsW k x) (hl : ReadsW k lo) (hc : Reads k carry) :
    ReadsW k (tapWord d x lo carry) := by
  intro i hi
  rw [tapWord, Vector.getElem_push]; split_ifs with hi'
  · exact tap_read_append hl (reads_sliceWord t d hx) i hi'
  · exact hc

private def IncInv (env : Environment K) {N t : ℕ} (x : Word N) (lo : Word t) (carry : Wire) : Prop :=
  wordVal env (sliceWord 0 t x) + 1 = wordVal env lo + 2^t * (carry.eval env).val

private theorem tap_value (env : Environment K) {N t : ℕ} (d : ℕ) (x : Word N) (hN : N ≤ t+d)
    {lo : Word t} {carry : Wire} (h : IncInv env x lo carry) :
    (wordVal env (tapWord d x lo carry) : ℤ) ≡ (wordVal env x : ℤ) + 1
      [ZMOD (modVal .mers d : ℤ)] := by
  have hx := tap_extend env x hN
  rw [← tap_join, wordVal_append] at hx
  unfold IncInv at h
  rw [Int.modEq_iff_dvd, tapWord, wordVal_push, wordVal_append, pow_add]
  refine ⟨-((2 : ℤ)^t * (carry.eval env).val), ?_⟩
  simp only [modVal, Nat.cast_sub (Nat.one_le_pow d 2 (by decide))]
  zify at h hx
  push_cast
  linear_combination h - hx

private theorem pref_succ (e : Environment K) {W t : ℕ} (x : Word W) (ht : t < W) :
    wordVal e (sliceWord 0 (t+1) x) =
      wordVal e (sliceWord 0 t x) + 2^t * (x[t].eval e).val := by
  rw [← wordVal_push]
  congr 1
  ext i hi
  rw [Vector.getElem_push]; split_ifs with h
  · simp [sliceWord]
  · have : i = t := by omega
    subst i
    simp [sliceWord, ht]

private theorem xor_parity (a b : K) (q : ℤ)
    (hl : 0 ≤ (b.val : ℤ) - a.val - 2*q) (hu : (b.val : ℤ) - a.val - 2*q ≤ 1) :
    (b.val : ℤ) - a.val - 2*q = (a + b).val := by
  rcases f2_cases a with rfl|rfl <;> rcases f2_cases b with rfl|rfl <;>
    simp only [zero_add, add_zero, show (0 : K).val = 0 by decide, show (1 : K) + 1 = 0 by decide, show (1 : K).val = 1 by decide] at * <;> omega

private theorem prefix_bit (e : Environment K) {W t : ℕ} (x y : Word W)
    (c : Wire) (ht : t < W)
    (h : wordVal e x + 1 = wordVal e y + 2^W * (c.eval e).val) :
    wordVal e (sliceWord 0 t x) + 1 =
      wordVal e (sliceWord 0 t y) + 2^t * ((x[t]+y[t]).eval e).val := by
  have hxy : (wordVal e x : ℤ) + 1 ≡ (wordVal e y : ℤ) [ZMOD (2:ℤ)^W] := by
    zify at h
    exact Int.modEq_iff_dvd.mpr ⟨-((c.eval e).val : ℤ), by linear_combination -h⟩
  have hm := ((wordVal_sliceWord_zero e (t+1) x ht).add (Int.ModEq.refl 1)).trans
    ((hxy.of_dvd (pow_dvd_pow 2 ht)).trans (wordVal_sliceWord_zero e (t+1) y ht).symm)
  rw [pref_succ e x ht, pref_succ e y ht, Int.modEq_iff_dvd, pow_succ] at hm
  obtain ⟨q,hq⟩ := hm
  push_cast at hq
  let d := ((y[t].eval e).val : ℤ) - (x[t].eval e).val - 2*q
  have hd : (wordVal e (sliceWord 0 t x) : ℤ) + 1 - wordVal e (sliceWord 0 t y) =
      2^t * d := by dsimp [d]; linear_combination -hq
  have hx := wordVal_lt e (sliceWord 0 t x)
  have hy := wordVal_lt e (sliceWord 0 t y)
  zify at hx hy
  have hp : (0 : ℤ) < 2^t := by positivity
  have hl : (2:ℤ)^t * (-1) < 2^t * d := by simp only [mul_neg_one]; omega
  have hu : (2:ℤ)^t * d ≤ 2^t * 1 := by rw [mul_one]; omega
  have hl' := lt_of_mul_lt_mul_left hl (le_of_lt hp)
  have hu' := le_of_mul_le_mul_left hu hp
  have hv : d = ((x[t]+y[t]).eval e).val :=
    xor_parity _ _ q (show 0 ≤ d by omega) hu'
  rw [hv] at hd
  zify
  linear_combination hd

/-- Increment an n-bit word with carry-in one. The first full-adder gate is
    redundant: the carry into bit one is the input's lowest bit, so the first
    sum and carry are affine in that bit. -/
def incWord : {n : ℕ} → Word n → Circuit K (Word n × Wire)
  | 0, _ => pure (#v[], (1 : Wire))
  | 1, x => pure (#v[x[0] + 1], x[0])
  | n + 2, x => do
    let (lo, c) ← incWord (vpop x)
    let (hi, cout) ← fullAdder x[n + 1] (0 : Wire) c
    return (lo.push hi, cout)

theorem incWord_cost : ∀ {n : ℕ} (x : Word n), CostIs (incWord x) ⟨n - 1, n - 1⟩
  | 0, _ => CostIs.pure _
  | 1, _ => CostIs.pure _
  | n + 2, x =>
    costIs_eq
      (CostIs.bind (incWord_cost (vpop x)) fun r =>
       CostIs.bind (fullAdder_cost x[n + 1] (0 : Wire) r.2) fun _ => CostIs.pure _)
      (by
        change (⟨n + 1 - 1, n + 1 - 1⟩ : Count) + (⟨1, 1⟩ + ⟨0, 0⟩) =
          ⟨n + 2 - 1, n + 2 - 1⟩
        congr 1 <;> omega)

theorem incWord_elab : ∀ {n : ℕ} (x : Word n), ElabSpec (incWord x) (n - 1)
  | 0, _ => ElabSpec.pure _
  | 1, _ => ElabSpec.pure _
  | n + 2, x =>
    ElabSpec.eq
      (ElabSpec.bind (incWord_elab (vpop x)) fun r =>
       ElabSpec.bind (fullAdder_elab x[n + 1] (0 : Wire) r.2) fun _ => ElabSpec.pure _)
      (by omega)

theorem incWord_checked {aff : Prop} :
    ∀ {n : ℕ} (x : Word n), (aff → GF2Core.AffineW x) →
      Checked aff (incWord x) (fun r => GF2Core.AffineW r.1 ∧ Affine r.2)
  | 0, _, _ => Checked.pure _ fun _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), affine_const 1⟩
  | 1, x, hx => Checked.pure _ fun h => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        have h1 : (1 : Wire) = Expression.const (1 : K) := rfl
        simpa [h1] using affine_add (hx h 0 (by decide)) (affine_const (1 : K))
      · exact hx h 0 (by decide)
  | n + 2, x, hx =>
    Checked.bind (incWord_checked (vpop x)
      (fun h i hi => by simpa using hx h i (Nat.lt_succ_of_lt hi))) fun r hr =>
    Checked.bind (fullAdder_checked x[n + 1] (0 : Wire) r.2
      (fun h => hx h (n + 1) (by omega)) (fun _ => affine_const 0) (fun h => (hr h).2)) fun r2 hr2 =>
    Checked.pure (r.1.push r2.1, r2.2) fun h => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]; exact (hr h).1 i him
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2 h).1
      · exact (hr2 h).2

theorem incWord_safe {k : ℕ} :
    ∀ {n : ℕ} (x : Word n), ReadsW k x →
      Safe k (incWord x) (fun m r => ReadsW m r.1 ∧ Reads m r.2)
  | 0, _, _ => Safe.pure _ fun _ _ =>
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), Reads.const _ 1⟩
  | 1, x, hx => Safe.pure _ fun m hm => by
      constructor
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        have h1 : (1 : Wire) = Expression.const (1 : K) := rfl
        simpa [h1] using ((hx 0 (by decide)).mono hm).add (Reads.const m 1)
      · simpa using (hx 0 (by decide)).mono hm
  | n + 2, x, hx =>
    Safe.bind (incWord_safe (vpop x)
      (fun i hi => by simpa using hx i (Nat.lt_succ_of_lt hi))) fun _ hm1 r hr =>
    Safe.bind (fullAdder_safe x[n + 1] (0 : Wire) r.2
      ((hx (n + 1) (by omega)).mono hm1) (Reads.const _ 0) hr.2) fun _ hm2 r2 hr2 =>
    Safe.pure (r.1.push r2.1, r2.2) fun _ hm3 => by
      constructor
      · intro i hi
        by_cases him : i < n + 1
        · rw [Vector.getElem_push_lt him]
          exact (hr.1 i him).mono (le_trans hm2 hm3)
        · have heq : i = n + 1 := by omega
          subst heq; rw [Vector.getElem_push_eq]; exact (hr2.1.mono hm3)
      · exact hr2.2.mono hm3

private theorem wordVal_one (env : Environment K) (a : Wire) :
    wordVal env (#v[a]) = (a.eval env).val := by
  simp [wordVal, toNat, wordAt, bitAt]

private theorem bit_add_one_val (a : K) :
    (a + 1).val + 2 * a.val = a.val + 1 := by
  have h11 : (1 : K) + 1 = 0 := by decide
  rcases f2_cases a with h0 | h1
  · simp [h0, show (1 : K).val = 1 by decide]
  · simp [h1, h11, show (1 : K).val = 1 by decide]

private theorem inc_step_eq {W wr rv a r21 r22 B : ℕ}
    (hr : W + 1 = wr + B * rv) (h2 : a + rv = r21 + 2 * r22) :
    W + B * a + 1 = wr + B * r21 + (B * 2) * r22 := by
  calc W + B * a + 1 = (W + 1) + B * a := by ring
    _ = (wr + B * rv) + B * a := by rw [hr]
    _ = wr + B * (rv + a) := by ring
    _ = wr + B * (a + rv) := by rw [Nat.add_comm rv a]
    _ = wr + B * (r21 + 2 * r22) := by rw [h2]
    _ = wr + B * r21 + (B * 2) * r22 := by ring

theorem incWord_sound (env : Environment K) :
    ∀ {n : ℕ} (x : Word n),
      soundJudge env (incWord x) (fun r =>
        wordVal env x + 1 = wordVal env r.1 + 2 ^ n * (r.2.eval env).val)
  | 0, _ => soundJudge.pure _ (by
      have h1 : ((1 : Wire).eval env).val = 1 := by
        change ((1 : K).val) = 1; decide
      simp [wordVal_zero_n, pow_succ, h1])
  | 1, x => soundJudge.pure _ (by
      have hx := wordVal_pop env x
      have hzero : wordVal env x.pop = 0 := wordVal_zero_n env _
      have hval : wordVal env x = (x[0].eval env).val := by
        rw [hx, hzero]; simp
      rw [hval, wordVal_one, pow_one]
      have hadd := bit_add_one_val (x[0].eval env)
      simpa [Expression.eval] using hadd.symm)
  | n + 2, x =>
    soundJudge.bind (incWord_sound env (vpop x)) fun r hr =>
    soundJudge.bind (fullAdder_sound env x[n + 1] (0 : Wire) r.2) fun r2 hr2 =>
    soundJudge.pure _ (by
      have hpop := wordVal_pop env x
      have h0 : ((0 : Wire).eval env).val = 0 := rfl
      have hr2' : (x[n + 1].eval env).val + (r.2.eval env).val =
          (r2.1.eval env).val + 2 * (r2.2.eval env).val := by
        simpa [h0] using hr2
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := by
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
      rw [hpow, wordVal_push, hpop]
      exact inc_step_eq hr hr2')

theorem incWord_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (x : Word n),
      completeJudge env (incWord x) (fun r =>
        wordVal env.toEnvironment x + 1 =
          wordVal env.toEnvironment r.1 + 2 ^ n * (r.2.eval env.toEnvironment).val)
  | 0, _ => completeJudge.pure _ (by
      have h1 : ((1 : Wire).eval env.toEnvironment).val = 1 := by
        change ((1 : K).val) = 1; decide
      simp [wordVal_zero_n, pow_succ, h1])
  | 1, x => completeJudge.pure _ (by
      have hx := wordVal_pop env.toEnvironment x
      have hzero : wordVal env.toEnvironment x.pop = 0 := wordVal_zero_n env.toEnvironment _
      have hval : wordVal env.toEnvironment x = (x[0].eval env.toEnvironment).val := by
        rw [hx, hzero]; simp
      rw [hval, wordVal_one, pow_one]
      have hadd := bit_add_one_val (x[0].eval env.toEnvironment)
      simpa [Expression.eval] using hadd.symm)
  | n + 2, x =>
    completeJudge.bind (incWord_complete env (vpop x)) fun r hr =>
    completeJudge.bind (fullAdder_complete env x[n + 1] (0 : Wire) r.2) fun r2 hr2 =>
    completeJudge.pure _ (by
      have hpop := wordVal_pop env.toEnvironment x
      have h0 : ((0 : Wire).eval env.toEnvironment).val = 0 := rfl
      have hr2' : (x[n + 1].eval env.toEnvironment).val +
            (r.2.eval env.toEnvironment).val =
          (r2.1.eval env.toEnvironment).val + 2 * (r2.2.eval env.toEnvironment).val := by
        simpa [h0] using hr2
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) * 2 := by
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
      rw [hpow, wordVal_push, hpop]
      exact inc_step_eq hr hr2')

/-- Increment a prefix. Before the last position the carry into bit t is the
    XOR of input and output t, so exposing any number of taps is affine. -/
abbrev PrefixResult (N : ℕ) := Word (N - 252 + 60) × Wire

def biasPrefix {N : ℕ} (x : Word N) : Circuit K (PrefixResult N) :=
  incWord (sliceWord 0 (N - 252 + 60) x)

def prefixCost (N : ℕ) : Count := ⟨N - 252 + 60 - 1, N - 252 + 60 - 1⟩

theorem biasPrefix_cost {N : ℕ} (x : Word N) : CostIs (biasPrefix x) (prefixCost N) :=
  incWord_cost _

theorem biasPrefix_elab {N : ℕ} (x : Word N) : ElabSpec (biasPrefix x) (N - 252 + 60 - 1) := by
  exact incWord_elab _

theorem biasPrefix_checked {aff : Prop} {N : ℕ} {x : Word N} (hx : aff → GF2Core.AffineW x) :
    Checked aff (biasPrefix x) (fun t => GF2Core.AffineW t.1 ∧ Affine t.2) :=
  incWord_checked _ (fun h => affine_sliceWord _ _ (hx h))

theorem biasPrefix_safe {k N : ℕ} {x : Word N} (hx : ReadsW k x) :
    Safe k (biasPrefix x) (fun m t => ReadsW m t.1 ∧ Reads m t.2) :=
  incWord_safe _ (reads_sliceWord _ _ hx)

def PrefixSpec (e : Environment K) {N : ℕ} (x : Word N) (r : PrefixResult N) :=
  IncInv e x r.1 r.2

theorem biasPrefix_sound (e : Environment K) {N : ℕ} (x : Word N) :
    soundJudge e (biasPrefix x) (PrefixSpec e x) := by
  unfold PrefixSpec IncInv
  simpa only [biasPrefix] using incWord_sound e (sliceWord 0 (N - 252 + 60) x)

theorem biasPrefix_complete (e : ProverEnvironment K) {N : ℕ} (x : Word N) :
    completeJudge e (biasPrefix x) (PrefixSpec e.toEnvironment x) := by
  unfold PrefixSpec IncInv
  simpa only [biasPrefix] using incWord_complete e (sliceWord 0 (N - 252 + 60) x)

private def pickCarry {N : ℕ} (x : Word N) (r : PrefixResult N) (t : ℕ) : Wire :=
  if h : t < N-252+60 then (sliceWord 0 (N-252+60) x)[t]+r.1[t] else r.2

abbrev tapLen (N d : ℕ) := N-252+(252-d)+d+1

def atPeriod {N : ℕ} (d : ℕ) (x : Word N) (r : PrefixResult N) : Word (tapLen N d) :=
  let t := N-252+(252-d)
  tapWord d x (sliceWord 0 t r.1) (pickCarry x r t)

theorem atPeriod_aff {N : ℕ} (d : ℕ) {x : Word N} {r : PrefixResult N}
    (hx : GF2Core.AffineW x) (hr : GF2Core.AffineW r.1 ∧ Affine r.2) :
    GF2Core.AffineW (atPeriod d x r) := by
  refine tap_aff d hx (affine_sliceWord _ _ hr.1) ?_
  unfold pickCarry; split_ifs with h
  · exact affine_add (affine_sliceWord _ _ hx _ h) (hr.1 _ h)
  · exact hr.2

theorem atPeriod_read {k N : ℕ} (d : ℕ) {x : Word N} {r : PrefixResult N}
    (hx : ReadsW k x) (hr : ReadsW k r.1 ∧ Reads k r.2) :
    ReadsW k (atPeriod d x r) := by
  refine tap_read d hx (reads_sliceWord _ _ hr.1) ?_
  unfold pickCarry; split_ifs with h
  · exact Reads.add (reads_sliceWord _ _ hx _ h) (hr.1 _ h)
  · exact hr.2

private theorem cut_prefix {W N t : ℕ} (x : Word N) (ht : t ≤ W) :
    sliceWord 0 t (sliceWord 0 W x) = sliceWord 0 t x := by
  ext i hi
  have h : i < W := by omega
  simp [sliceWord, h]

private theorem cut_same {W : ℕ} (x : Word W) :
    sliceWord 0 W x = x := by
  ext i hi
  simp [sliceWord, hi]

private theorem pick_inv (e : Environment K) {N : ℕ} {x : Word N} {r : PrefixResult N}
    (h : PrefixSpec e x r) (t : ℕ) (ht : t ≤ N-252+60) :
    IncInv e x (sliceWord 0 t r.1) (pickCarry x r t) := by
  unfold pickCarry; split_ifs with hlt
  · have g := prefix_bit e (sliceWord 0 (N-252+60) x) r.1 r.2 hlt h
    rw [cut_prefix x ht] at g
    exact g
  · have h' : t = N-252+60 := by omega
    subst t
    rw [cut_same]
    exact h

theorem atPeriod_val (e : Environment K) {N : ℕ} {x : Word N} {r : PrefixResult N}
    (d : ℕ) (hd : 192 ≤ d) (h : PrefixSpec e x r) :
    (wordVal e (atPeriod d x r) : ℤ) ≡ (wordVal e x : ℤ) + 1
      [ZMOD (modVal .mers d : ℤ)] :=
  tap_value e d x (by omega) (pick_inv e h (N-252+(252-d)) (by omega))

end Solution.BabyJubJubScalarMulGF2.GF2RnsOps
