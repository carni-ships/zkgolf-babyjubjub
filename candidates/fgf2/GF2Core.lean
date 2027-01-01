import Clean.Circuit
import Clean.Circuit.Loops
import Challenge.Utils.F2Bits
import Challenge.Utils.CostR1CS
import Challenge.Utils.WitgenIR
import Mathlib.Tactic.LinearCombination

/-!
# Core GF(2) R1CS circuit primitives and compositional proof combinators

Over `K = F 2`, every wire is automatically a bit (`0` or `1`), `+` is XOR (0 allocs,
0 constraints), and `*` is AND (1 alloc, 1 R1CS constraint). Nondeterministic witnesses
(`allocWord`) allocate `n` bits with 0 constraints.
-/

namespace Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core

open Challenge.F2Bits Challenge.CostR1CS Challenge.WitgenIR

abbrev K := F p2
abbrev Wire := Expression K
abbrev Word (n : ℕ) := Vector Wire n

abbrev AffineW {n : ℕ} (w : Word n) : Prop :=
  ∀ i (hi : i < n), Affine w[i]

def constBit (b : Bool) : Wire := if b then (1 : Wire) else (0 : Wire)

def constWord (n : ℕ) (v : ℕ) : Word n :=
  Vector.ofFn fun i : Fin n => constBit (v.testBit i.val)

def wordVal (env : Environment K) {n : ℕ} (w : Word n) : ℕ :=
  toNat (w.map (Expression.eval env))

/-! ## Field `F 2` arithmetic helpers -/

theorem f2_val_lt (x : K) : x.val < 2 := x.val_lt

theorem f2_cases (x : K) : x = 0 ∨ x = 1 := by
  have h : x.val = 0 ∨ x.val = 1 := by have hlt : x.val < 2 := x.val_lt; omega
  rcases h with h0 | h1
  · left; exact (ZMod.val_eq_zero x).mp h0
  · right
    have : x = (x.val : K) := (ZMod.natCast_zmod_val x).symm
    rw [this, h1]; rfl

theorem f2_add_self (x : K) : x + x = 0 := by
  rcases f2_cases x with rfl | rfl <;> decide

theorem f2_eq_iff_add_eq_zero (x y : K) : x = y ↔ x + y = 0 := by
  rcases f2_cases x with rfl | rfl <;> rcases f2_cases y with rfl | rfl <;> decide

theorem f2_neg_eq (x : K) : -x = x := by
  rcases f2_cases x with rfl | rfl <;> decide

theorem f2_sub_eq_add (x y : K) : x - y = x + y := by
  rw [sub_eq_add_neg, f2_neg_eq]

theorem f2_fullAdder_val (a b cin : K) :
    a.val + b.val + cin.val =
      (a + b + cin).val + 2 * ((a + cin) * (b + cin) + cin).val := by
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;>
  rcases f2_cases cin with rfl | rfl <;> decide

theorem f2_halfAdder_val (a b : K) :
    a.val + b.val = (a + b).val + 2 * (a * b).val := by
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;> decide

theorem f2_and_val (a b : K) : (a * b).val = a.val * b.val := by
  rcases f2_cases a with rfl | rfl <;>
  rcases f2_cases b with rfl | rfl <;> decide

theorem f2_mux_val (s x y : K) :
    s * (x + y) + y = if s = 1 then x else y := by
  rcases f2_cases s with rfl | rfl <;>
  rcases f2_cases x with rfl | rfl <;>
  rcases f2_cases y with rfl | rfl <;> decide

theorem f2_not_val (a : K) : (1 + a).val = 1 - a.val := by
  rcases f2_cases a with rfl | rfl <;> decide

/-! ## `wordVal` lemmas -/

theorem wordVal_eq_sum (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env w = ∑ j ∈ Finset.range n, (w[j]?.getD 0 |> Expression.eval env).val * 2 ^ j := by
  unfold wordVal toNat wordAt
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  simp [bitAt, hjn]

theorem wordVal_pop (env : Environment K) {m : ℕ} (w : Word (m + 1)) :
    wordVal env w = wordVal env w.pop + 2 ^ m * (w[m].eval env).val := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjms : j < m + 1 := Nat.lt_succ_of_lt hjm
    simp [bitAt, hjm, hjms]
  · simp [bitAt, Nat.mul_comm]

theorem wordVal_lt (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env w < 2 ^ n := by
  induction n with
  | zero => simp [wordVal, toNat, wordAt]
  | succ m ih =>
    rw [wordVal_pop, pow_succ']
    have hprev := ih w.pop
    have hbit : (w[m].eval env).val ≤ 1 := Nat.le_of_lt_succ (f2_val_lt _)
    have hmul : 2 ^ m * (w[m].eval env).val ≤ 2 ^ m := by simpa using Nat.mul_le_mul_left (2 ^ m) hbit
    omega

theorem wordVal_zero_n (env : Environment K) (w : Word 0) : wordVal env w = 0 := by
  simp [wordVal, toNat, wordAt]

theorem wordVal_constBit (env : Environment K) (b : Bool) :
    ((constBit b).eval env).val = if b then 1 else 0 := by
  cases b
  · simp [constBit, Expression.eval]
  · change (1 : K).val = 1; decide

theorem wordVal_constWord (env : Environment K) (n v : ℕ) :
    wordVal env (constWord n v) = v % 2 ^ n := by
  induction n with
  | zero => simp [wordVal, toNat, wordAt, Nat.mod_one]
  | succ m ih =>
    rw [wordVal_pop]
    have hpop : wordVal env (constWord (m + 1) v).pop = wordVal env (constWord m v) := by
      unfold wordVal toNat wordAt constWord
      simp only [Nat.mul_zero, Nat.zero_add]
      apply Finset.sum_congr rfl
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      simp [bitAt, hjm]
    rw [hpop, ih]
    have htop : (((constWord (m + 1) v)[m]).eval env).val = (v / 2 ^ m) % 2 := by
      simp only [constWord, Vector.getElem_ofFn, wordVal_constBit]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hmod2 : (v / 2 ^ m) % 2 = 0 ∨ (v / 2 ^ m) % 2 = 1 := by omega
      rcases hmod2 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htop]
    have h1 : 2 ^ m * (v / 2 ^ m) + v % 2 ^ m = v := Nat.div_add_mod v (2 ^ m)
    have h2 : 2 * (v / 2 ^ m / 2) + (v / 2 ^ m) % 2 = v / 2 ^ m := Nat.div_add_mod (v / 2 ^ m) 2
    have h3 : v = 2 ^ (m + 1) * (v / 2 ^ m / 2) + (v % 2 ^ m + 2 ^ m * ((v / 2 ^ m) % 2)) := by
      rw [pow_succ']
      calc v = 2 ^ m * (v / 2 ^ m) + v % 2 ^ m := h1.symm
        _ = 2 ^ m * (2 * (v / 2 ^ m / 2) + (v / 2 ^ m) % 2) + v % 2 ^ m := by rw [h2]
        _ = 2 * 2 ^ m * (v / 2 ^ m / 2) + (v % 2 ^ m + 2 ^ m * ((v / 2 ^ m) % 2)) := by ring
    have hlt : v % 2 ^ m + 2 ^ m * ((v / 2 ^ m) % 2) < 2 ^ (m + 1) := by
      have hm1 := Nat.mod_lt v (Nat.two_pow_pos m)
      have hm2 : (v / 2 ^ m) % 2 ≤ 1 := by omega
      have hmul : 2 ^ m * ((v / 2 ^ m) % 2) ≤ 2 ^ m := by simpa using Nat.mul_le_mul_left (2 ^ m) hm2
      rw [pow_succ']; omega
    conv_rhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

theorem wordVal_ext (env : Environment K) {n : ℕ} {a b : Word n}
    (h : ∀ i (hi : i < n), a[i].eval env = b[i].eval env) :
    wordVal env a = wordVal env b := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  simp [bitAt, hjn, h j hjn]

theorem wordVal_append (env : Environment K) {m n : ℕ} (a : Word m) (b : Word n) :
    wordVal env (a ++ b) = wordVal env a + 2 ^ m * wordVal env b := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hjmn : j < m + n := Nat.lt_add_right n hjm
    simp [bitAt, hjm, hjmn, Vector.getElem_append_left hjm]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hjmn : m + j < m + n := Nat.add_lt_add_left hjn m
    have hget : (a ++ b)[m + j] = b[j] := by
      rw [Vector.getElem_append_right hjmn (Nat.le_add_right m j)]
      simp
    simp only [bitAt, hjmn, hjn, getElem?_pos, Option.getD_some, Vector.getElem_map, hget, pow_add]
    ring

theorem wordVal_push (env : Environment K) {n : ℕ} (a : Word n) (b : Wire) :
    wordVal env (a.push b) = wordVal env a + 2 ^ n * (b.eval env).val := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hjns : j < n + 1 := Nat.lt_succ_of_lt hjn
    simp [bitAt, hjn, hjns, Vector.getElem_push_lt hjn]
  · simp [bitAt, Nat.mul_comm]

theorem wordVal_sum_bits (env : Environment K) {n : ℕ} (w : Word n) :
    wordVal env w = ∑ j : Fin n, (w[j.val].eval env).val * 2 ^ j.val := by
  unfold wordVal toNat wordAt
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  simp [bitAt, hjn]

/-! ## Compositional proof combinators -/

section Combinators

variable {α β : Type}

/-- Soundness judgement. -/
def soundJudge (env : Environment K) (c : Circuit K α) (p : α → Prop) : Prop :=
  ∀ n, ConstraintsHold.Soundness env (c.operations n) →
    p (c.output n) ∧ Operations.Requirements env (c.operations n)

/-- Completeness judgement. -/
def completeJudge (env : ProverEnvironment K) (c : Circuit K α) (p : α → Prop) : Prop :=
  ∀ n, env.UsesLocalWitnessesCompleteness n (c.operations n) →
    p (c.output n) ∧ ConstraintsHold.Completeness env (c.operations n)

theorem soundJudge.pure {env : Environment K} (a : α) {p : α → Prop} (h : p a) :
    soundJudge env (pure a) p := fun _ _ => ⟨h, trivial⟩

theorem completeJudge.pure {env : ProverEnvironment K} (a : α) {p : α → Prop} (h : p a) :
    completeJudge env (pure a) p := fun _ _ => ⟨h, trivial⟩

theorem soundJudge.bind {env : Environment K} {c : Circuit K α} {f : α → Circuit K β}
    {p : α → Prop} {q : β → Prop} (hc : soundJudge env c p) (hf : ∀ a, p a → soundJudge env (f a) q) :
    soundJudge env (c >>= f) q := by
  intro n holds
  obtain ⟨h₁, h₂⟩ := Circuit.bind_forAllNoOffset.mp holds
  obtain ⟨hval, hreq⟩ := hc n h₁
  obtain ⟨hout, hreq'⟩ := hf _ hval _ h₂
  exact ⟨hout, Circuit.bind_forAllNoOffset.mpr ⟨hreq, hreq'⟩⟩

theorem completeJudge.bind {env : ProverEnvironment K} {c : Circuit K α} {f : α → Circuit K β}
    {p : α → Prop} {q : β → Prop} (hc : completeJudge env c p) (hf : ∀ a, p a → completeJudge env (f a) q) :
    completeJudge env (c >>= f) q := by
  intro n hw
  obtain ⟨h₁, h₂⟩ := (Circuit.ConstraintsHold.bind_usesLocalWitnesses n).mp hw
  obtain ⟨hval, hc₁⟩ := hc n h₁
  obtain ⟨hout, hc₂⟩ := hf _ hval _ h₂
  exact ⟨hout, Circuit.bind_forAllNoOffset.mpr ⟨hc₁, hc₂⟩⟩

theorem soundJudge.weaken {env : Environment K} {c : Circuit K α} {p q : α → Prop}
    (hc : soundJudge env c p) (h : ∀ a, p a → q a) : soundJudge env c q :=
  fun n hs => ⟨h _ (hc n hs).1, (hc n hs).2⟩

theorem completeJudge.weaken {env : ProverEnvironment K} {c : Circuit K α} {p q : α → Prop}
    (hc : completeJudge env c p) (h : ∀ a, p a → q a) : completeJudge env c q :=
  fun n hs => ⟨h _ (hc n hs).1, (hc n hs).2⟩

theorem costIs_eq {c : Circuit K α} {c₁ c₂ : Count} (h : CostIs c c₁) (heq : c₁ = c₂) :
    CostIs c c₂ := heq ▸ h

/-- Plain operations: only `witness` and `assert` (no subcircuits, lookups, or interactions). -/
def PlainOps : Operations K → Prop
  | [] => True
  | .witness _ _ :: ops => PlainOps ops
  | .assert _ :: ops => PlainOps ops
  | .lookup _ :: _ => False
  | .interact _ :: _ => False
  | .subcircuit _ :: _ => False

theorem plainOps_append {ops₁ ops₂ : Operations K} :
    PlainOps (ops₁ ++ ops₂) ↔ PlainOps ops₁ ∧ PlainOps ops₂ := by
  induction ops₁ with
  | nil => simp [PlainOps]
  | cons op ops ih =>
    cases op <;> simp [PlainOps, ih]

theorem plainOps_subcircuitsConsistent {ops : Operations K} (h : PlainOps ops) (n : ℕ) :
    ops.SubcircuitsConsistent n := by
  induction ops generalizing n with
  | nil => trivial
  | cons op ops ih =>
    cases op with
    | witness m c => exact ⟨trivial, ih h (m + n)⟩
    | assert e => exact ⟨trivial, ih h n⟩
    | lookup _ => exact False.elim h
    | interact _ => exact False.elim h
    | subcircuit _ => exact False.elim h

theorem plainOps_channelsLawful {ops : Operations K} (h : PlainOps ops) :
    ops.ChannelsLawful [] := by
  have hsub : ops.subcircuitChannelsWithGuarantees = [] := by
    induction ops with
    | nil => rfl
    | cons op ops ih =>
      cases op
      · exact ih h
      · exact ih h
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
  have hsc : ops.SubcircuitChannelsLawful := by
    clear hsub
    intro s hs
    exfalso
    induction ops with
    | nil => simp [Operations.subcircuits] at hs
    | cons op ops ih =>
      cases op
      · exact ih h hs
      · exact ih h hs
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
  have hin : ∀ env, ops.InChannelsOrGuarantees [] env := by
    intro env
    clear hsub hsc
    induction ops with
    | nil => trivial
    | cons op ops ih =>
      cases op with
      | witness _ _ => exact ⟨trivial, ih h⟩
      | assert _ => exact ⟨trivial, ih h⟩
      | lookup _ => exact False.elim h
      | interact _ => exact False.elim h
      | subcircuit _ => exact False.elim h
  exact ⟨by rw [hsub]; exact List.nil_subset _, hin, hsc⟩

theorem plainOps_reqChannelsLawful {ops : Operations K} (h : PlainOps ops) :
    ops.RequirementsChannelsLawful [] [] := by
  have hsub : ops.subcircuitChannelsWithRequirements = [] := by
    induction ops with
    | nil => rfl
    | cons op ops ih =>
      cases op
      · exact ih h
      · exact ih h
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
  have hsh : ops.shallowChannels = [] := by
    clear hsub
    induction ops with
    | nil => rfl
    | cons op ops ih =>
      cases op
      · exact ih h
      · exact ih h
      · exact False.elim h
      · exact False.elim h
      · exact False.elim h
  refine ⟨by rw [hsub]; exact List.nil_subset _, ?_, ?_⟩
  · intro ch hch; rw [hsh] at hch; simp at hch
  · intro env hsh'
    clear hsub hsh hsh'
    induction ops with
    | nil => trivial
    | cons op ops ih =>
      cases op with
      | witness _ _ => exact ⟨trivial, ih h⟩
      | assert _ => exact ⟨trivial, ih h⟩
      | lookup _ => exact False.elim h
      | interact _ => exact False.elim h
      | subcircuit _ => exact False.elim h

/-- Elaboration metadata: fixed `localLength` and `PlainOps`. -/
structure ElabSpec (c : Circuit K α) (len : ℕ) : Prop where
  length_eq : ∀ n, c.localLength n = len
  plain : ∀ n, PlainOps (c.operations n)

theorem ElabSpec.pure (a : α) : ElabSpec (pure a) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

theorem ElabSpec.bind {c : Circuit K α} {f : α → Circuit K β} {l₁ l₂ : ℕ}
    (hc : ElabSpec c l₁) (hf : ∀ a, ElabSpec (f a) l₂) :
    ElabSpec (c >>= f) (l₁ + l₂) where
  length_eq n := by
    rw [Circuit.bind_localLength_eq, hc.length_eq n, (hf _).length_eq _]
  plain n := by
    rw [Circuit.bind_operations_eq, plainOps_append]
    exact ⟨hc.plain n, (hf _).plain _⟩

theorem ElabSpec.eq {c : Circuit K α} {l₁ l₂ : ℕ} (h : ElabSpec c l₁) (heq : l₁ = l₂) :
    ElabSpec c l₂ := heq ▸ h

/-- Rank-1 R1CS + WitgenIR + affine output. -/
structure Checked (aff : Prop) (c : Circuit K α) (post : α → Prop) : Prop where
  rank : aff → IsR1CSCirc c
  ir : UsesIRCirc c
  output : ∀ n, aff → post (c.output n)

theorem Checked.pure {aff : Prop} {p : α → Prop} (a : α) (ha : aff → p a) :
    Checked aff (pure a) p :=
  ⟨fun _ => IsR1CSCirc.pure _, UsesIRCirc.pure _, fun _ => ha⟩

theorem Checked.bind {aff : Prop} {p : α → Prop} {q : β → Prop} {c : Circuit K α}
    {f : α → Circuit K β} (h : Checked aff c p)
    (hf : ∀ v, (aff → p v) → Checked aff (f v) q) : Checked aff (c >>= f) q where
  rank ha := IsR1CSCirc.bind_out (h.rank ha) fun n => (hf _ (h.output n)).rank ha
  ir n := by
    rw [Circuit.bind_operations_eq, operationsUseIR_append]
    exact ⟨h.ir n, (hf _ (h.output n)).ir _⟩
  output n := (hf _ (h.output n)).output _

theorem Checked.weaken {aff : Prop} {p q : α → Prop} {c : Circuit K α}
    (h : Checked aff c p) (hpq : ∀ v, p v → q v) : Checked aff c q :=
  ⟨h.rank, h.ir, fun n ha => hpq _ (h.output n ha)⟩

/-- Computable witnesses + reads-below tracking. -/
def Reads (n : ℕ) (e : Wire) : Prop :=
  ProverEnvironment.OnlyAccessedBelow n (fun env : ProverEnvironment K => e.eval env.toEnvironment)

def ReadsW (n : ℕ) {m : ℕ} (w : Word m) : Prop :=
  ∀ i (hi : i < m), Reads n w[i]

def Safe (n : ℕ) (c : Circuit K α) (p : ℕ → α → Prop) : Prop :=
  ∀ k, n ≤ k → c.ComputableWitnesses k ∧ p (k + c.localLength k) (c.output k)

theorem Reads.const (n : ℕ) (c : K) : Reads n (.const c) :=
  fun _ _ _ => rfl

theorem Reads.var {n k : ℕ} (hk : k < n) : Reads n (.var ⟨k⟩) :=
  fun _ _ h => h k hk

theorem Reads.add {n : ℕ} {a b : Wire} (ha : Reads n a) (hb : Reads n b) : Reads n (a + b) :=
  fun env env' h => congrArg₂ (· + ·) (ha env env' h) (hb env env' h)

theorem Reads.mul {n : ℕ} {a b : Wire} (ha : Reads n a) (hb : Reads n b) : Reads n (a * b) :=
  fun env env' h => congrArg₂ (· * ·) (ha env env' h) (hb env env' h)

theorem Reads.mono {n m : ℕ} {e : Wire} (h : Reads n e) (hnm : n ≤ m) : Reads m e :=
  fun env env' ha => h env env' (ProverEnvironment.agreesBelow_of_le ha hnm)

theorem ReadsW.mono {n m k : ℕ} {w : Word k} (h : ReadsW n w) (hnm : n ≤ m) : ReadsW m w :=
  fun i hi => (h i hi).mono hnm

theorem ReadsW.constWord (n m v : ℕ) : ReadsW n (constWord m v) := by
  intro i hi
  simp only [GF2Core.constWord, Vector.getElem_ofFn, GF2Core.constBit]
  cases v.testBit i <;> exact Reads.const n _

theorem Safe.pure {n : ℕ} (a : α) {p : ℕ → α → Prop} (h : ∀ k, n ≤ k → p k a) :
    Safe n (pure a) p :=
  fun k hk => ⟨fun _ _ => trivial, h k hk⟩

theorem Safe.bind {n : ℕ} {c : Circuit K α} {f : α → Circuit K β}
    {p : ℕ → α → Prop} {q : ℕ → β → Prop}
    (hc : Safe n c p)
    (hf : ∀ k, n ≤ k → ∀ a, p k a → Safe k (f a) q) :
    Safe n (c >>= f) q := by
  intro k hk
  obtain ⟨h₁, ha⟩ := hc k hk
  obtain ⟨h₂, hb⟩ := hf _ (by omega) _ ha _ le_rfl
  constructor
  · intro e e'
    unfold Operations.ComputableWitnesses Operations.forAllFlat
    rw [Circuit.bind_forAll]
    exact ⟨h₁ e e', h₂ e e'⟩
  · simpa only [Circuit.bind_output_eq, Circuit.bind_localLength_eq, Nat.add_assoc] using hb

theorem Safe.weaken {n : ℕ} {c : Circuit K α} {p q : ℕ → α → Prop}
    (h : Safe n c p) (hpq : ∀ k a, p k a → q k a) : Safe n c q :=
  fun k hk => ⟨(h k hk).1, hpq _ _ (h k hk).2⟩

/-! ## Affine & R1CS row helpers -/

theorem affine_const (c : K) : Affine (.const c) := by
  simp [Affine, degree]

theorem affine_var (i : ℕ) : Affine (.var ⟨i⟩ : Wire) := by
  simp [Affine, degree]

theorem affine_add {a b : Wire} (ha : Affine a) (hb : Affine b) : Affine (a + b) := by
  change max (degree a) (degree b) ≤ 1
  exact Nat.max_le.mpr ⟨ha, hb⟩

theorem affine_constWord (n v : ℕ) : AffineW (constWord n v) := by
  intro i hi
  simp only [GF2Core.constWord, Vector.getElem_ofFn, GF2Core.constBit]
  cases v.testBit i <;> exact affine_const _

private theorem r1csProducts_of_affine {e : Wire} (he : degree e ≤ 1) :
    r1csProducts e = some 0 := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | add x y ihx ihy =>
    simp only [degree, Nat.max_le] at he
    simp [r1csProducts, ihx he.1, ihy he.2]
  | mul x y ihx ihy =>
    simp only [degree] at he
    by_cases hx : degree x = 0
    · simp [r1csProducts, hx, ihy (by omega)]
    · have hy : degree y = 0 := by omega
      simp [r1csProducts, hx, hy, ihx (by omega)]

theorem isR1CSRow_of_affine {a : Wire} (ha : Affine a) : isR1CSRow a := by
  unfold isR1CSRow
  rw [r1csProducts_of_affine ha]
  omega

theorem isR1CSRow_mul_add {a b c : Wire} (ha : Affine a) (hb : Affine b) (hc : Affine c) :
    isR1CSRow (a * b + c) := by
  have hmul : ∃ k, r1csProducts (a * b) = some k ∧ k ≤ 1 := by
    unfold r1csProducts
    by_cases hda : degree a = 0
    · rw [if_pos hda]; exact ⟨0, r1csProducts_of_affine hb, by omega⟩
    · rw [if_neg hda]
      by_cases hdb : degree b = 0
      · rw [if_pos hdb]; exact ⟨0, r1csProducts_of_affine ha, by omega⟩
      · rw [if_neg hdb, if_pos ⟨ha, hb⟩]; exact ⟨1, rfl, by omega⟩
  obtain ⟨k, hk, hkle⟩ := hmul
  unfold isR1CSRow
  change (match r1csProducts (.add (a * b) c) with | some m => m ≤ 1 | none => False)
  have h1 : r1csProducts (.add (a * b) c) = some (k + 0) := by
    change (match r1csProducts (a * b), r1csProducts c with | some m, some n => some (m + n) | _, _ => none) = some (k + 0)
    rw [hk, r1csProducts_of_affine hc]
  rw [h1]; omega

/-! ## Primitive GF(2) R1CS gates -/

/-- Assert `a = b` in `F 2` via `a + b = 0`. Cost: `⟨0, 1⟩`. -/
def assertEqWire (a b : Wire) : Circuit K Unit :=
  Circuit.assertZero (a + b)

theorem assertEqWire_cost (a b : Wire) : CostIs (assertEqWire a b) ⟨0, 1⟩ :=
  fun _ => rfl

theorem assertEqWire_elab (a b : Wire) : ElabSpec (assertEqWire a b) 0 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

theorem assertEqWire_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (assertEqWire a b) (fun _ => True) where
  rank h := fun _ => ⟨isR1CSRow_of_affine (affine_add (ha h) (hb h)), trivial⟩
  ir _ := trivial
  output _ _ := trivial

theorem assertEqWire_safe (n : ℕ) (a b : Wire) :
    Safe n (assertEqWire a b) (fun _ _ => True) :=
  fun _ _ => ⟨fun _ _ => ⟨trivial, trivial⟩, trivial⟩

theorem assertEqWire_sound (env : Environment K) (a b : Wire) :
    soundJudge env (assertEqWire a b) (fun _ => a.eval env = b.eval env) := by
  intro n hs
  refine ⟨?_, ⟨trivial, trivial⟩⟩
  have h0 : (a + b).eval env = 0 := hs.1
  exact (f2_eq_iff_add_eq_zero _ _).mpr h0

theorem assertEqWire_complete (env : ProverEnvironment K) (a b : Wire)
    (heq : a.eval env.toEnvironment = b.eval env.toEnvironment) :
    completeJudge env (assertEqWire a b) (fun _ => True) := by
  intro n _
  refine ⟨trivial, ?_, trivial⟩
  exact (f2_eq_iff_add_eq_zero _ _).mp heq

/-- Helper for scalar witness `Safe`. -/
theorem witnessField_safe {n : ℕ} (e : Witgen.FExpr K)
    (he : ∀ k, n ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      (Witgen.WitgenIR.ofFExpr e).eval env = (Witgen.WitgenIR.ofFExpr e).eval env') :
    Safe n (Circuit.witnessField e) Reads := by
  intro k hk
  constructor
  · intro env env'
    exact ⟨he k hk env env', trivial⟩
  · intro env env' h
    exact h k (by change k < k + 1; omega)

/-- AND gate: returns `c` with `c = a * b`. Cost: `⟨1, 1⟩`. -/
def andGate (a b : Wire) : Circuit K Wire := do
  let c ← Circuit.witnessField (.mul (.expr a) (.expr b))
  Circuit.assertZero (a * b + c)
  return c

theorem andGate_cost (a b : Wire) : CostIs (andGate a b) ⟨1, 1⟩ :=
  fun _ => rfl

theorem andGate_elab (a b : Wire) : ElabSpec (andGate a b) 1 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

theorem andGate_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (andGate a b) Affine where
  rank h n := ⟨isR1CSRow_mul_add (ha h) (hb h) (affine_var n), trivial⟩
  ir _ := ⟨trivial, trivial⟩
  output n _ := affine_var n

theorem andGate_safe {n : ℕ} (a b : Wire) (ha : Reads n a) (hb : Reads n b) :
    Safe n (andGate a b) Reads := by
  unfold andGate
  apply Safe.bind (witnessField_safe _ fun k hk env env' h => by
    have h1 : a.eval env.toEnvironment = a.eval env'.toEnvironment := ha.mono hk env env' h
    have h2 : b.eval env.toEnvironment = b.eval env'.toEnvironment := hb.mono hk env env' h
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval]
    exact congrArg (fun x : K => #v[x]) (congrArg₂ (· * ·) h1 h2))
  intro k _ c hc
  apply Safe.bind (assertEqWire_safe k _ _ : Safe k (Circuit.assertZero _) (fun _ _ => True))
  intro k' hk' _ _
  exact Safe.pure c fun m hm => hc.mono (le_trans hk' hm)

theorem andGate_sound (env : Environment K) (a b : Wire) :
    soundJudge env (andGate a b) (fun c => c.eval env = a.eval env * b.eval env) := by
  intro n hs
  refine ⟨?_, ⟨trivial, trivial, trivial⟩⟩
  have h0 : (a * b + .var ⟨n⟩).eval env = 0 := hs.2.1
  change (Expression.var ⟨n⟩).eval env = a.eval env * b.eval env
  exact ((f2_eq_iff_add_eq_zero _ _).mpr h0).symm

theorem andGate_complete (env : ProverEnvironment K) (a b : Wire) :
    completeJudge env (andGate a b) (fun c => c.eval env.toEnvironment = a.eval env.toEnvironment * b.eval env.toEnvironment) := by
  intro n hw
  have hc : (Expression.var ⟨n⟩).eval env.toEnvironment = a.eval env.toEnvironment * b.eval env.toEnvironment := by
    have h1 := hw.1 ⟨0, by omega⟩
    simpa [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Expression.eval] using h1
  refine ⟨hc, ⟨trivial, ?_, trivial⟩⟩
  change a.eval env.toEnvironment * b.eval env.toEnvironment + (Expression.var ⟨n⟩).eval env.toEnvironment = 0
  rw [hc, f2_add_self]

/-- MUX gate: returns `x` if `s = 1`, `y` if `s = 0`. Cost: `⟨1, 1⟩`. -/
def muxGate (s x y : Wire) : Circuit K Wire := do
  let out ← Circuit.witnessField (.add (.mul (.expr s) (.add (.expr x) (.expr y))) (.expr y))
  Circuit.assertZero (s * (x + y) + (out + y))
  return out

theorem muxGate_cost (s x y : Wire) : CostIs (muxGate s x y) ⟨1, 1⟩ :=
  fun _ => rfl

theorem muxGate_elab (s x y : Wire) : ElabSpec (muxGate s x y) 1 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

theorem muxGate_checked {aff : Prop} (s x y : Wire)
    (hs : aff → Affine s) (hx : aff → Affine x) (hy : aff → Affine y) :
    Checked aff (muxGate s x y) Affine where
  rank h n := ⟨isR1CSRow_mul_add (hs h) (affine_add (hx h) (hy h)) (affine_add (affine_var n) (hy h)), trivial⟩
  ir _ := ⟨trivial, trivial⟩
  output n _ := affine_var n

theorem muxGate_safe {n : ℕ} (s x y : Wire) (hs : Reads n s) (hx : Reads n x) (hy : Reads n y) :
    Safe n (muxGate s x y) Reads := by
  unfold muxGate
  apply Safe.bind (witnessField_safe _ fun k hk env env' h => by
    have h1 : s.eval env.toEnvironment = s.eval env'.toEnvironment := hs.mono hk env env' h
    have h2 : x.eval env.toEnvironment = x.eval env'.toEnvironment := hx.mono hk env env' h
    have h3 : y.eval env.toEnvironment = y.eval env'.toEnvironment := hy.mono hk env env' h
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval]
    exact congrArg (fun v : K => #v[v]) (by rw [h1, h2, h3]))
  intro k _ out hout
  apply Safe.bind (assertEqWire_safe k _ _ : Safe k (Circuit.assertZero _) (fun _ _ => True))
  intro k' hk' _ _
  exact Safe.pure out fun m hm => hout.mono (le_trans hk' hm)

theorem muxGate_sound (env : Environment K) (s x y : Wire) :
    soundJudge env (muxGate s x y) (fun out =>
      out.eval env = if s.eval env = 1 then x.eval env else y.eval env) := by
  intro n hs
  refine ⟨?_, ⟨trivial, trivial, trivial⟩⟩
  have h0 : (s * (x + y) + (.var ⟨n⟩ + y)).eval env = 0 := hs.2.1
  change (Expression.var ⟨n⟩).eval env = if s.eval env = 1 then x.eval env else y.eval env
  rw [← f2_mux_val]
  have h1 : s.eval env * (x.eval env + y.eval env) + ((Expression.var ⟨n⟩).eval env + y.eval env) = 0 := h0
  rw [f2_eq_iff_add_eq_zero]
  linear_combination h1

theorem muxGate_complete (env : ProverEnvironment K) (s x y : Wire) :
    completeJudge env (muxGate s x y) (fun out =>
      out.eval env.toEnvironment = if s.eval env.toEnvironment = 1 then x.eval env.toEnvironment else y.eval env.toEnvironment) := by
  intro n hw
  have hout : (Expression.var ⟨n⟩).eval env.toEnvironment =
      s.eval env.toEnvironment * (x.eval env.toEnvironment + y.eval env.toEnvironment) + y.eval env.toEnvironment := by
    have h1 := hw.1 ⟨0, by omega⟩
    simpa [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Expression.eval] using h1
  refine ⟨?_, ⟨trivial, ?_, trivial⟩⟩
  · change (Expression.var ⟨n⟩).eval env.toEnvironment = _
    rw [hout, f2_mux_val]
  · change s.eval env.toEnvironment * (x.eval env.toEnvironment + y.eval env.toEnvironment) +
      ((Expression.var ⟨n⟩).eval env.toEnvironment + y.eval env.toEnvironment) = 0
    rw [hout]
    have h1 := f2_add_self (s.eval env.toEnvironment * (x.eval env.toEnvironment + y.eval env.toEnvironment))
    have h2 := f2_add_self (y.eval env.toEnvironment)
    linear_combination h1 + h2

/-- Half adder: returns `(sum, cout)` with `a + b = sum + 2 * cout`. Cost: `⟨1, 1⟩`. -/
def halfAdder (a b : Wire) : Circuit K (Wire × Wire) := do
  let cout ← andGate a b
  return (a + b, cout)

theorem halfAdder_cost (a b : Wire) : CostIs (halfAdder a b) ⟨1, 1⟩ :=
  costIs_eq (CostIs.bind (andGate_cost a b) fun _ => CostIs.pure _) rfl

theorem halfAdder_elab (a b : Wire) : ElabSpec (halfAdder a b) 1 :=
  (ElabSpec.bind (andGate_elab a b) fun _ => ElabSpec.pure _).eq rfl

theorem halfAdder_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Checked aff (halfAdder a b) (fun r => Affine r.1 ∧ Affine r.2) :=
  Checked.bind (andGate_checked a b ha hb) fun c hc =>
    Checked.pure (a + b, c) fun h => ⟨affine_add (ha h) (hb h), hc h⟩

theorem halfAdder_safe {n : ℕ} (a b : Wire) (ha : Reads n a) (hb : Reads n b) :
    Safe n (halfAdder a b) (fun k r => Reads k r.1 ∧ Reads k r.2) :=
  Safe.bind (andGate_safe a b ha hb) fun _ hk c hc =>
    Safe.pure (a + b, c) fun _ hm => ⟨(ha.mono (le_trans hk hm)).add (hb.mono (le_trans hk hm)), hc.mono hm⟩

theorem halfAdder_sound (env : Environment K) (a b : Wire) :
    soundJudge env (halfAdder a b) (fun r =>
      (a.eval env).val + (b.eval env).val = (r.1.eval env).val + 2 * (r.2.eval env).val) :=
  soundJudge.bind (andGate_sound env a b) fun c hc =>
    soundJudge.pure (a + b, c) (by
      change (a.eval env).val + (b.eval env).val = (a.eval env + b.eval env).val + 2 * (c.eval env).val
      rw [hc]; exact f2_halfAdder_val _ _)

theorem halfAdder_complete (env : ProverEnvironment K) (a b : Wire) :
    completeJudge env (halfAdder a b) (fun r =>
      (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val =
        (r.1.eval env.toEnvironment).val + 2 * (r.2.eval env.toEnvironment).val) :=
  completeJudge.bind (andGate_complete env a b) fun c hc =>
    completeJudge.pure (a + b, c) (by
      change (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val =
        (a.eval env.toEnvironment + b.eval env.toEnvironment).val + 2 * (c.eval env.toEnvironment).val
      rw [hc]; exact f2_halfAdder_val _ _)

/-- Full adder: returns `(sum, cout)` with `a + b + cin = sum + 2 * cout`, where `cout` is a single
`var` wire (preventing expression blowup in ripple chains). Cost: `⟨1, 1⟩`. -/
def fullAdder (a b cin : Wire) : Circuit K (Wire × Wire) := do
  let cout ← Circuit.witnessField (.add (.mul (.add (.expr a) (.expr cin)) (.add (.expr b) (.expr cin))) (.expr cin))
  Circuit.assertZero ((a + cin) * (b + cin) + (cout + cin))
  return (a + b + cin, cout)

theorem fullAdder_cost (a b cin : Wire) : CostIs (fullAdder a b cin) ⟨1, 1⟩ :=
  fun _ => rfl

theorem fullAdder_elab (a b cin : Wire) : ElabSpec (fullAdder a b cin) 1 :=
  ⟨fun _ => rfl, fun _ => trivial⟩

theorem fullAdder_checked {aff : Prop} (a b cin : Wire)
    (ha : aff → Affine a) (hb : aff → Affine b) (hc : aff → Affine cin) :
    Checked aff (fullAdder a b cin) (fun r => Affine r.1 ∧ Affine r.2) where
  rank h n := ⟨isR1CSRow_mul_add (affine_add (ha h) (hc h)) (affine_add (hb h) (hc h))
    (affine_add (affine_var n) (hc h)), trivial⟩
  ir _ := ⟨trivial, trivial⟩
  output n h := ⟨affine_add (affine_add (ha h) (hb h)) (hc h), affine_var n⟩

theorem fullAdder_safe {n : ℕ} (a b cin : Wire)
    (ha : Reads n a) (hb : Reads n b) (hc : Reads n cin) :
    Safe n (fullAdder a b cin) (fun k r => Reads k r.1 ∧ Reads k r.2) := by
  unfold fullAdder
  apply Safe.bind (witnessField_safe _ fun k hk env env' h => by
    have h1 : a.eval env.toEnvironment = a.eval env'.toEnvironment := ha.mono hk env env' h
    have h2 : b.eval env.toEnvironment = b.eval env'.toEnvironment := hb.mono hk env env' h
    have h3 : cin.eval env.toEnvironment = cin.eval env'.toEnvironment := hc.mono hk env env' h
    simp only [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval]
    exact congrArg (fun v : K => #v[v]) (by rw [h1, h2, h3]))
  intro k hk cout hcout
  apply Safe.bind (assertEqWire_safe k _ _ : Safe k (Circuit.assertZero _) (fun _ _ => True))
  intro _ hk' _ _
  exact Safe.pure (a + b + cin, cout) fun _ hm =>
    ⟨((ha.mono (le_trans hk (le_trans hk' hm))).add (hb.mono (le_trans hk (le_trans hk' hm)))).add
      (hc.mono (le_trans hk (le_trans hk' hm))), hcout.mono (le_trans hk' hm)⟩

theorem fullAdder_sound (env : Environment K) (a b cin : Wire) :
    soundJudge env (fullAdder a b cin) (fun r =>
      (a.eval env).val + (b.eval env).val + (cin.eval env).val =
        (r.1.eval env).val + 2 * (r.2.eval env).val) := by
  intro n hs
  refine ⟨?_, ⟨trivial, trivial, trivial⟩⟩
  have h0 : ((a + cin) * (b + cin) + (.var ⟨n⟩ + cin)).eval env = 0 := hs.2.1
  have hcout : (Expression.var ⟨n⟩).eval env =
      (a.eval env + cin.eval env) * (b.eval env + cin.eval env) + cin.eval env := by
    rw [f2_eq_iff_add_eq_zero]
    have h1 : (a.eval env + cin.eval env) * (b.eval env + cin.eval env) +
        ((Expression.var ⟨n⟩).eval env + cin.eval env) = 0 := h0
    linear_combination h1
  change (a.eval env).val + (b.eval env).val + (cin.eval env).val =
    (a.eval env + b.eval env + cin.eval env).val + 2 * ((Expression.var ⟨n⟩).eval env).val
  rw [hcout]
  exact f2_fullAdder_val _ _ _

theorem fullAdder_complete (env : ProverEnvironment K) (a b cin : Wire) :
    completeJudge env (fullAdder a b cin) (fun r =>
      (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val + (cin.eval env.toEnvironment).val =
        (r.1.eval env.toEnvironment).val + 2 * (r.2.eval env.toEnvironment).val) := by
  intro n hw
  have hcout : (Expression.var ⟨n⟩).eval env.toEnvironment =
      (a.eval env.toEnvironment + cin.eval env.toEnvironment) *
        (b.eval env.toEnvironment + cin.eval env.toEnvironment) + cin.eval env.toEnvironment := by
    have h1 := hw.1 ⟨0, by omega⟩
    simpa [Witgen.WitgenIR.eval_ofFExpr, Witgen.FExpr.eval, Expression.eval] using h1
  refine ⟨?_, ⟨trivial, ?_, trivial⟩⟩
  · change (a.eval env.toEnvironment).val + (b.eval env.toEnvironment).val + (cin.eval env.toEnvironment).val =
      (a.eval env.toEnvironment + b.eval env.toEnvironment + cin.eval env.toEnvironment).val +
        2 * ((Expression.var ⟨n⟩).eval env.toEnvironment).val
    rw [hcout]; exact f2_fullAdder_val _ _ _
  · change (a.eval env.toEnvironment + cin.eval env.toEnvironment) *
        (b.eval env.toEnvironment + cin.eval env.toEnvironment) +
        ((Expression.var ⟨n⟩).eval env.toEnvironment + cin.eval env.toEnvironment) = 0
    rw [hcout]
    have h1 := f2_add_self ((a.eval env.toEnvironment + cin.eval env.toEnvironment) *
        (b.eval env.toEnvironment + cin.eval env.toEnvironment))
    have h2 := f2_add_self (cin.eval env.toEnvironment)
    linear_combination h1 + h2

/-- Allocate `n` nondeterministic witness bits via `WitgenIR`. Cost: `⟨n, 0⟩`. -/
def allocWord (n : ℕ) (ir : Witgen.WitgenIR K n) : Circuit K (Word n) :=
  witnessIR (fields n) ir

theorem allocWord_cost (n : ℕ) (ir : Witgen.WitgenIR K n) :
    CostIs (allocWord n ir) ⟨n, 0⟩ := by
  intro offset
  unfold allocWord witnessIR
  simp [operationCount, flatOperationCount, Count.zero, size]; rfl

theorem allocWord_elab (n : ℕ) (ir : Witgen.WitgenIR K n) :
    ElabSpec (allocWord n ir) n where
  length_eq offset := by unfold allocWord witnessIR; simp [Circuit.localLength, Operations.localLength, size]
  plain offset := by unfold allocWord witnessIR; simp [PlainOps]

theorem allocWord_checked {aff : Prop} (n : ℕ) (ir : Witgen.WitgenIR K n) (hir : IsIR ir) :
    Checked aff (allocWord n ir) AffineW where
  rank _ := IsR1CSCirc.witnessIR (fields n) ir
  ir := UsesIRCirc.witnessIR (fields n) ir hir
  output offset _ := by
    intro i hi
    unfold allocWord witnessIR
    simp only [Circuit.output, varFromOffset, fromElements, size, Vector.getElem_mapRange]
    exact affine_var (offset + i)

theorem allocWord_safe {m n : ℕ} (ir : Witgen.WitgenIR K n)
    (hir : ∀ k, m ≤ k → ∀ env env' : ProverEnvironment K, env.AgreesBelow k env' →
      ir.eval env = ir.eval env') :
    Safe m (allocWord n ir) (fun k w => ReadsW k w) := by
  intro k hk
  constructor
  · intro env env'
    exact ⟨hir k hk env env', trivial⟩
  · intro i hi
    unfold allocWord witnessIR
    simp only [Circuit.output, Circuit.localLength, Operations.localLength, varFromOffset, fromElements, Vector.getElem_mapRange, size]
    exact Reads.var (by omega)

theorem allocWord_sound (env : Environment K) (n : ℕ) (ir : Witgen.WitgenIR K n) :
    soundJudge env (allocWord n ir) (fun _ => True) :=
  fun _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩

theorem allocWord_complete (env : ProverEnvironment K) (n : ℕ) (ir : Witgen.WitgenIR K n) :
    completeJudge env (allocWord n ir) (fun w =>
      w.map (Expression.eval env.toEnvironment) = ir.eval env) := by
  intro offset hw
  refine ⟨?_, ⟨trivial, trivial⟩⟩
  have h1 := hw.1
  ext i hi
  unfold allocWord witnessIR
  simp only [Circuit.output, Vector.getElem_map, varFromOffset, fromElements, size, Vector.getElem_mapRange, Expression.eval]
  exact h1 ⟨i, hi⟩

/-- Assert two `n`-bit words are equal bit-by-bit. Cost: `⟨0, n⟩`. -/
def assertEqWord : {n : ℕ} → Word n → Word n → Circuit K Unit
  | 0, _, _ => pure ()
  | m + 1, a, b => do
    assertEqWire a[m] b[m]
    assertEqWord a.pop b.pop

theorem assertEqWord_cost : ∀ {n : ℕ} (a b : Word n), CostIs (assertEqWord a b) ⟨0, n⟩
  | 0, _, _ => CostIs.pure ()
  | m + 1, a, b =>
    costIs_eq (CostIs.bind (assertEqWire_cost a[m] b[m]) fun _ =>
      assertEqWord_cost a.pop b.pop) (by
        change (⟨0 + 0, 1 + m⟩ : Count) = ⟨0, m + 1⟩
        congr 1; omega)

theorem assertEqWord_elab : ∀ {n : ℕ} (a b : Word n), ElabSpec (assertEqWord a b) 0
  | 0, _, _ => ElabSpec.pure ()
  | m + 1, a, b =>
    (ElabSpec.bind (assertEqWire_elab a[m] b[m]) fun _ =>
      assertEqWord_elab a.pop b.pop).eq rfl

theorem assertEqWord_checked {aff : Prop} :
    ∀ {n : ℕ} (a b : Word n), (aff → AffineW a) → (aff → AffineW b) →
      Checked aff (assertEqWord a b) (fun _ => True)
  | 0, _, _, _, _ => Checked.pure () (fun _ => trivial)
  | m + 1, a, b, ha, hb =>
    Checked.bind (assertEqWire_checked a[m] b[m] (fun h => ha h m (Nat.lt_succ_self m))
      (fun h => hb h m (Nat.lt_succ_self m))) fun _ _ =>
      assertEqWord_checked a.pop b.pop
        (fun h i hi => by simpa [Vector.getElem_pop] using ha h i (Nat.lt_succ_of_lt hi))
        (fun h i hi => by simpa [Vector.getElem_pop] using hb h i (Nat.lt_succ_of_lt hi))

theorem assertEqWord_safe : ∀ {n : ℕ} (k : ℕ) (a b : Word n),
    Safe k (assertEqWord a b) (fun _ _ => True)
  | 0, _, _, _ => Safe.pure () (fun _ _ => trivial)
  | m + 1, k, a, b =>
    Safe.bind (assertEqWire_safe k a[m] b[m]) fun k' _ _ _ =>
      assertEqWord_safe k' a.pop b.pop

theorem assertEqWord_sound (env : Environment K) :
    ∀ {n : ℕ} (a b : Word n),
      soundJudge env (assertEqWord a b) (fun _ => wordVal env a = wordVal env b)
  | 0, a, b => soundJudge.pure () (by rw [wordVal_zero_n, wordVal_zero_n])
  | m + 1, a, b =>
    soundJudge.bind (assertEqWire_sound env a[m] b[m]) fun _ hm =>
      soundJudge.weaken (assertEqWord_sound env a.pop b.pop) fun _ hlo => by
        rw [wordVal_pop env a, wordVal_pop env b, hlo, hm]

theorem assertEqWord_complete (env : ProverEnvironment K) :
    ∀ {n : ℕ} (a b : Word n),
      wordVal env.toEnvironment a = wordVal env.toEnvironment b →
      completeJudge env (assertEqWord a b) (fun _ => True)
  | 0, _, _, _ => completeJudge.pure () trivial
  | m + 1, a, b, heq => by
    rw [wordVal_pop env.toEnvironment a, wordVal_pop env.toEnvironment b] at heq
    have hla : wordVal env.toEnvironment a.pop < 2 ^ m := wordVal_lt env.toEnvironment a.pop
    have hlb : wordVal env.toEnvironment b.pop < 2 ^ m := wordVal_lt env.toEnvironment b.pop
    have hva : (a[m].eval env.toEnvironment).val < 2 := f2_val_lt _
    have hvb : (b[m].eval env.toEnvironment).val < 2 := f2_val_lt _
    have htop_val : (a[m].eval env.toEnvironment).val = (b[m].eval env.toEnvironment).val := by
      rcases (by omega : (a[m].eval env.toEnvironment).val = 0 ∨ (a[m].eval env.toEnvironment).val = 1) with ha0 | ha1
      · rcases (by omega : (b[m].eval env.toEnvironment).val = 0 ∨ (b[m].eval env.toEnvironment).val = 1) with hb0 | hb1
        · rw [ha0, hb0]
        · rw [ha0, hb1] at heq; simp at heq; omega
      · rcases (by omega : (b[m].eval env.toEnvironment).val = 0 ∨ (b[m].eval env.toEnvironment).val = 1) with hb0 | hb1
        · rw [ha1, hb0] at heq; simp at heq; omega
        · rw [ha1, hb1]
    have htop : a[m].eval env.toEnvironment = b[m].eval env.toEnvironment := by
      have ha' := ZMod.natCast_zmod_val (a[m].eval env.toEnvironment)
      have hb' := ZMod.natCast_zmod_val (b[m].eval env.toEnvironment)
      rw [← ha', ← hb', htop_val]
    have hlo : wordVal env.toEnvironment a.pop = wordVal env.toEnvironment b.pop := by
      rw [htop_val] at heq; omega
    exact completeJudge.bind (assertEqWire_complete env a[m] b[m] htop) fun _ _ =>
      assertEqWord_complete env a.pop b.pop hlo

end Combinators

end Solution.BabyJubJubScalarMulFixedBaseGF2.GF2Core
