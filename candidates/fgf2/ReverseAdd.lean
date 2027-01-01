import Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsMod

/-! Assert an addition *backwards* from its prescribed sum. A column's
incoming carry is the parity of its two inputs and the sum bit. The one
quadratic row in that column checks its outgoing carry. No carry witnesses. -/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
open Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Arith

def requireColumn (a b d out : Wire) : Circuit K Unit :=
  Circuit.assertZero ((a + b) * (b + d) + (a + out))

private theorem column_eq (a b d out : K) :
    ((a + b) * (b + d) + (a + out) = 0) ↔
    a.val + b.val + (a + b + d).val = d.val + 2 * out.val := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
    rcases f2_cases d with rfl | rfl <;> rcases f2_cases out with rfl | rfl <;> decide

theorem requireColumn_cost (a b d out : Wire) :
    CostIs (requireColumn a b d out) ⟨0, 1⟩ := fun _ => rfl

theorem requireColumn_elab (a b d out : Wire) :
    ElabSpec (requireColumn a b d out) 0 := ⟨fun _ => rfl, fun _ => trivial⟩

theorem requireColumn_safe (k : ℕ) (a b d out : Wire) :
    Safe k (requireColumn a b d out) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

theorem requireColumn_checked {aff : Prop} (a b d out : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hd : aff → Affine d)
    (ho : aff → Affine out) : Checked aff (requireColumn a b d out) (fun _ => True) where
  rank h := fun _ => ⟨isR1CSRow_mul_add (affine_add (ha h) (hb h))
    (affine_add (hb h) (hd h)) (affine_add (ha h) (ho h)), trivial⟩
  ir _ := trivial
  output _ _ := trivial

theorem requireColumn_sound (env : Environment K) (a b d out : Wire) :
    soundJudge env (requireColumn a b d out) (fun _ =>
      (a.eval env).val + (b.eval env).val + ((a + b + d).eval env).val =
      (d.eval env).val + 2 * (out.eval env).val) := by
  intro _ hs
  exact ⟨(column_eq (a.eval env) (b.eval env) (d.eval env) (out.eval env)).mp hs.1,
    trivial, trivial⟩

theorem requireColumn_complete (env : ProverEnvironment K) (a b d out : Wire)
    (heq : (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val +
        ((a + b + d).eval env.toEnvironment).val =
      (d.eval env.toEnvironment).val + 2 * (out.eval env.toEnvironment).val) :
    completeJudge env (requireColumn a b d out) (fun _ => True) := by
  intro _ _
  exact ⟨trivial, (column_eq (a.eval env.toEnvironment) (b.eval env.toEnvironment)
    (d.eval env.toEnvironment) (out.eval env.toEnvironment)).mpr heq, trivial⟩

def revCarry : {n : ℕ} → Word n → Word n → Word n → Wire → Wire
  | 0, _, _, _, out => out
  | m + 1, a, b, d, _ => revCarry a.pop b.pop d.pop (a[m] + b[m] + d[m])

theorem revCarry_pos {n : ℕ} (hn : 1 ≤ n) (a b d : Word n) (out : Wire) :
    revCarry a b d out = a[0] + b[0] + d[0] := by
  induction n generalizing out with
  | zero => omega
  | succ n ih =>
    rw [revCarry]
    cases n with
    | zero => rfl
    | succ m => rw [ih (by omega)]; simp only [Vector.getElem_pop']

theorem revCarry_affine {n : ℕ} {a b d : Word n} {out : Wire}
    (ha : GF2Core.AffineW a) (hb : GF2Core.AffineW b)
    (hd : GF2Core.AffineW d) (ho : Affine out) : Affine (revCarry a b d out) := by
  by_cases hn : 1 ≤ n
  · rw [revCarry_pos hn]
    exact affine_add (affine_add (ha 0 hn) (hb 0 hn)) (hd 0 hn)
  · obtain rfl : n = 0 := by omega
    exact ho

def reverseRows : {n : ℕ} → Word n → Word n → Word n → Wire → Circuit K Unit
  | 0, _, _, _, _ => pure ()
  | m + 1, a, b, d, out => do
    requireColumn a[m] b[m] d[m] out
    reverseRows a.pop b.pop d.pop (a[m] + b[m] + d[m])

theorem reverseRows_cost : ∀ {n : ℕ} (a b d : Word n) (out : Wire),
    CostIs (reverseRows a b d out) ⟨0, n⟩
  | 0, _, _, _, _ => CostIs.pure ()
  | m + 1, a, b, d, out =>
    costIs_eq (CostIs.bind (requireColumn_cost a[m] b[m] d[m] out) fun _ =>
      reverseRows_cost a.pop b.pop d.pop (a[m] + b[m] + d[m])) (by
        change (⟨0 + 0, 1 + m⟩ : Count) = ⟨0, m + 1⟩
        congr 1; omega)

theorem reverseRows_elab : ∀ {n : ℕ} (a b d : Word n) (out : Wire),
    ElabSpec (reverseRows a b d out) 0
  | 0, _, _, _, _ => ElabSpec.pure ()
  | m + 1, a, b, d, out =>
    (ElabSpec.bind (requireColumn_elab a[m] b[m] d[m] out) fun _ =>
      reverseRows_elab a.pop b.pop d.pop (a[m] + b[m] + d[m])).eq rfl

theorem reverseRows_safe : ∀ {n : ℕ} (k : ℕ) (a b d : Word n) (out : Wire),
    Safe k (reverseRows a b d out) (fun _ _ => True)
  | 0, k, _, _, _, _ => Safe.pure () fun _ _ => trivial
  | m + 1, k, a, b, d, out =>
    Safe.bind (requireColumn_safe k a[m] b[m] d[m] out) fun k' _ _ _ =>
      reverseRows_safe k' a.pop b.pop d.pop (a[m] + b[m] + d[m])

private theorem aff_pop {m : ℕ} {a : Word (m + 1)} (ha : GF2Core.AffineW a) : GF2Core.AffineW a.pop :=
  fun i hi => by simpa [Vector.getElem_pop] using ha i (Nat.lt_succ_of_lt hi)

theorem reverseRows_checked {aff : Prop} : ∀ {n : ℕ} (a b d : Word n) (out : Wire),
    (aff → GF2Core.AffineW a) → (aff → GF2Core.AffineW b) → (aff → GF2Core.AffineW d) →
    (aff → Affine out) →
    Checked aff (reverseRows a b d out) (fun _ => True)
  | 0, _, _, _, _, _, _, _, _ => Checked.pure () fun _ => trivial
  | m + 1, a, b, d, out, ha, hb, hd, ho =>
    Checked.bind (requireColumn_checked a[m] b[m] d[m] out
      (fun h => ha h m (Nat.lt_succ_self m)) (fun h => hb h m (Nat.lt_succ_self m))
      (fun h => hd h m (Nat.lt_succ_self m)) ho) fun _ _ =>
    reverseRows_checked a.pop b.pop d.pop (a[m] + b[m] + d[m])
      (fun h => aff_pop (ha h)) (fun h => aff_pop (hb h)) (fun h => aff_pop (hd h))
      (fun h => affine_add (affine_add (ha h m (Nat.lt_succ_self m))
        (hb h m (Nat.lt_succ_self m))) (hd h m (Nat.lt_succ_self m)))

theorem reverseRows_sound (env : Environment K) :
    ∀ {n : ℕ} (a b d : Word n) (out : Wire),
    soundJudge env (reverseRows a b d out) (fun _ =>
      wordVal env a + wordVal env b + ((revCarry a b d out).eval env).val =
      wordVal env d + 2 ^ n * (out.eval env).val)
  | 0, a, b, d, out =>
    soundJudge.pure () (by simp [wordVal_zero_n, revCarry])
  | m + 1, a, b, d, out =>
    soundJudge.bind (requireColumn_sound env a[m] b[m] d[m] out) fun _ hc =>
      soundJudge.weaken (reverseRows_sound env a.pop b.pop d.pop (a[m] + b[m] + d[m]))
        fun _ hl => by
          rw [revCarry, wordVal_pop env a, wordVal_pop env b, wordVal_pop env d, pow_succ]
          simp only [Nat.add_sub_cancel] at hl
          linarith only [hl, congrArg (fun x : ℕ => 2 ^ m * x) hc]

theorem reverse_split_column {A B D R : ℕ} {a b d cin out : K}
    (ha : A < R) (hb : B < R) (hd : D < R)
    (heq : A + R * a.val + (B + R * b.val) + cin.val =
      D + R * d.val + R * 2 * out.val) :
    a.val + b.val + (a + b + d).val = d.val + 2 * out.val ∧
    A + B + cin.val = D + R * (a + b + d).val := by
  have hi := f2_val_lt cin
  have hlo : a.val + b.val ≤ d.val + 2 * out.val := by
    by_contra! h
    have hh := Nat.mul_le_mul_left R h
    simp only [Nat.mul_add] at hh
    nlinarith
  have hup : d.val + 2 * out.val ≤ a.val + b.val + 1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left R h
    simp only [Nat.mul_add] at hh
    nlinarith
  have he : a.val + b.val + (a + b + d).val = d.val + 2 * out.val := by
    clear heq hi ha hb hd
    rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl <;>
      rcases f2_cases d with rfl | rfl <;> rcases f2_cases out with rfl | rfl <;>
      revert hlo hup <;> decide
  exact ⟨he, by linarith only [heq, congrArg (fun x : ℕ => R * x) he]⟩

theorem reverseRows_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a b d : Word n) (cin out : Wire),
    wordVal env.toEnvironment a + wordVal env.toEnvironment b + (cin.eval env.toEnvironment).val =
    wordVal env.toEnvironment d + 2 ^ n * (out.eval env.toEnvironment).val →
    completeJudge env (reverseRows a b d out) (fun _ => (revCarry a b d out).eval env.toEnvironment = cin.eval env.toEnvironment)
  | 0, a, b, d, cin, out, heq => by
    simp only [wordVal_zero_n, pow_zero, one_mul, zero_add] at heq
    exact completeJudge.pure () (by
      simp only [revCarry]
      rw [← ZMod.natCast_zmod_val (cin.eval env.toEnvironment),
        ← ZMod.natCast_zmod_val (out.eval env.toEnvironment), heq])
  | m + 1, a, b, d, cin, out, heq => by
    rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b,
      wordVal_pop env.toEnvironment d, pow_succ] at heq
    obtain ⟨hc, hl⟩ := reverse_split_column (a := a[m].eval env.toEnvironment)
      (b := b[m].eval env.toEnvironment) (d := d[m].eval env.toEnvironment)
      (cin := cin.eval env.toEnvironment) (out := out.eval env.toEnvironment)
      (wordVal_lt env.toEnvironment a.pop) (wordVal_lt env.toEnvironment b.pop)
      (wordVal_lt env.toEnvironment d.pop) heq
    rw [revCarry]
    exact completeJudge.bind (requireColumn_complete env a[m] b[m] d[m] out hc) fun _ _ =>
      reverseRows_complete env a.pop b.pop d.pop cin (a[m] + b[m] + d[m]) hl

def reverseAdd {n : ℕ} (a b d : Word n) (cin out : Wire) : Circuit K Unit := do
  reverseRows a b d out
  assertEqWire cin (revCarry a b d out)

theorem reverseAdd_cost {n : ℕ} (a b d : Word n) (cin out : Wire) :
    CostIs (reverseAdd a b d cin out) ⟨0, n + 1⟩ :=
  costIs_eq (CostIs.bind (reverseRows_cost a b d out) fun _ =>
    assertEqWire_cost cin (revCarry a b d out)) rfl

theorem reverseAdd_elab {n : ℕ} (a b d : Word n) (cin out : Wire) :
    ElabSpec (reverseAdd a b d cin out) 0 :=
  ElabSpec.bind (reverseRows_elab a b d out) fun _ => assertEqWire_elab cin (revCarry a b d out)

theorem reverseAdd_safe {n : ℕ} (k : ℕ) (a b d : Word n) (cin out : Wire) :
    Safe k (reverseAdd a b d cin out) (fun _ _ => True) :=
  Safe.bind (reverseRows_safe k a b d out) fun k' _ _ _ => assertEqWire_safe k' cin (revCarry a b d out)

theorem reverseAdd_checked {aff : Prop} {n : ℕ} (a b d : Word n) (cin out : Wire)
    (ha : aff → GF2Core.AffineW a) (hb : aff → GF2Core.AffineW b)
    (hd : aff → GF2Core.AffineW d) (hi : aff → Affine cin) (ho : aff → Affine out) :
    Checked aff (reverseAdd a b d cin out) (fun _ => True) :=
  Checked.bind (reverseRows_checked a b d out ha hb hd ho) fun _ _ =>
    assertEqWire_checked cin _ hi fun h => revCarry_affine (ha h) (hb h) (hd h) (ho h)

theorem reverseAdd_sound (env : Environment K) {n : ℕ} (a b d : Word n) (cin out : Wire) :
    soundJudge env (reverseAdd a b d cin out) (fun _ =>
      wordVal env a + wordVal env b + (cin.eval env).val =
      wordVal env d + 2 ^ n * (out.eval env).val) :=
  soundJudge.bind (reverseRows_sound env a b d out) fun _ hr =>
    soundJudge.weaken (assertEqWire_sound env cin _) fun _ h => by rw [h]; exact hr

theorem reverseAdd_complete (env : ProverEnvironment K) {n : ℕ} (a b d : Word n) (cin out : Wire)
    (heq : wordVal env.toEnvironment a + wordVal env.toEnvironment b + (cin.eval env.toEnvironment).val =
    wordVal env.toEnvironment d + 2 ^ n * (out.eval env.toEnvironment).val) :
    completeJudge env (reverseAdd a b d cin out) (fun _ => True) :=
  completeJudge.bind (reverseRows_complete env a b d cin out heq) fun _ hr =>
    assertEqWire_complete env cin _ hr.symm


def lowWire : {n : ℕ} → Word n → Wire
  | 0, _ => 0
  | _ + 1, a => a[0]

theorem affine_lowWire {n : ℕ} {a : Word n} (ha : GF2Core.AffineW a) :
    Affine (lowWire a) := by
  cases n with
  | zero => exact affine_const 0
  | succ m => exact ha 0 (by omega)

theorem lowWire_eval (env : Environment K) : ∀ {n : ℕ} (a : Word n),
    (lowWire a).eval env = (wordVal env a : K)
  | 0, a => by rw [wordVal_zero_n, Nat.cast_zero]; rfl
  | 1, a => by
    rw [wordVal_pop, wordVal_zero_n, pow_zero, one_mul, zero_add, ZMod.natCast_zmod_val]; rfl
  | m + 2, a => by
    rw [wordVal_pop, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : K) = 0 by decide, zero_pow (by omega : m + 1 ≠ 0), zero_mul,
        add_zero, ← lowWire_eval env a.pop]
    change a[0].eval env = (a.pop[0]'(by omega)).eval env
    rw [Vector.getElem_pop]

theorem revCarry_eval (env : Environment K) {n : ℕ} (hn : 1 ≤ n)
    (a b d : Word n) (out : Wire) :
    (revCarry a b d out).eval env =
    (wordVal env a : K) + (wordVal env b : K) + (wordVal env d : K) := by
  rw [revCarry_pos hn, ← lowWire_eval, ← lowWire_eval, ← lowWire_eval]
  cases n with
  | zero => omega
  | succ m => rfl

theorem add_twice_cancel (x y : K) : x + y + y = x := by rw [add_assoc, f2_add_self, add_zero]

theorem wordVal_repeated (env : Environment K) (n : ℕ) (a : Wire) :
    wordVal env (Vector.replicate n a) = (2 ^ n - 1) * (a.eval env).val := by
  induction n with
  | zero => simp [wordVal_zero_n]
  | succ n ih =>
    have hpop : (Vector.replicate (n + 1) a).pop = Vector.replicate n a := by
      ext i hi
      simp
    rw [wordVal_pop, hpop, ih, Vector.getElem_replicate, ← add_mul, pow_succ]
    have h := Nat.one_le_pow n 2 (by decide)
    congr 1
    omega

theorem bitQuotient {A t M : ℕ} (ht : t < M) (hA : A < t + 2 * M)
    (h : (M : ℤ) ∣ ((A : ℤ) - (t : ℤ))) :
    A = t ∨ A = t + M := by
  obtain ⟨z, hz⟩ := h
  have hM : (0 : ℤ) < M := by omega
  have hz' : z = 0 ∨ z = 1 := by
    rcases le_or_gt z (-1) with hlo | hlo
    · have := mul_le_mul_of_nonneg_left hlo hM.le
      omega
    rcases le_or_gt 2 z with hhi | hhi
    · have := mul_le_mul_of_nonneg_left hhi hM.le
      omega
    omega
  rcases hz' with rfl | rfl <;> simp at hz <;> omega

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2RnsOps
