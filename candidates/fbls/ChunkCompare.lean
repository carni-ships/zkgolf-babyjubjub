import Solution.BabyJubJubScalarMulFixedBaseBLS12381.FineDigits

/-! A canonical range check using one short comparison certificate.
Dᵢ = ⌊q / 2^(16i)⌋ − ⌊x / 2^(16i)⌋. For x < q the first differing
chunk from the top gives 1 ≤ Dᵢ < 2^16. Conversely any such topValue proves x < q.
The circuit guesses the positive difference t, then checks that t is a root
of the factored polynomial ∏ᵢ(t − Dᵢ). -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.ChunkCompare
open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

def topValue (x i : ℕ) : ℕ := x / 2 ^ (16 * i)

def diff (bits : Vector Wire 254) (i : ℕ) : Wire :=
  constWire (topValue q i) - bitsSum bits (16*i) (254 - 16*i)

theorem diff_affine {bits : Vector Wire 254}
    (hb : ∀ i : Fin 254, Affine bits[i]) (i : ℕ) : Affine (diff bits i) :=
  (Affine.const _).sub (bitsSum_affine _ _ _ hb)

theorem diff_reads {n : ℕ} {bits : Vector Wire 254}
    (hb : ∀ i : Fin 254, Access.Reads n bits[i]) (i : ℕ) : Access.Reads n (diff bits i) :=
  Access.minus (Access.constReads _ _) (bitsSum_reads _ _ _ hb)

theorem diff_eval {env : Environment Host} {bits : Vector Wire 254} {v : Host}
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v)
    (i : ℕ) (hi : i < 16) :
    (diff bits i).eval env = (topValue q i : Host) - topValue v.val i := by
  have hi' : 16*i ≤ 254 := by omega
  have hp : 2 ^ (254 - 16*i) < scalarPrime :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 254 (16*i))) (by decide)
  have he := (bitsSum_eval env bits v hv hb (16*i) (254 - 16*i) (by omega) hp).2
  have hm : v.val / 2 ^ (16*i) < 2 ^ (254 - 16*i) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hi']
    exact hv
  rw [Nat.mod_eq_of_lt hm] at he
  simp only [diff, circuit_norm, constWire, he, topValue]

def pick (bits : Vector Wire 254) : ℕ → Witgen.FExpr Host
  | 0 => .const 0
  | i + 1 => .ite (.feq (.expr (diff bits i)) (.const 0)) (pick bits i) (.expr (diff bits i))

def picked (env : Environment Host) (bits : Vector Wire 254) : ℕ → Host
  | 0 => 0
  | i + 1 => if (diff bits i).eval env = 0 then picked env bits i else (diff bits i).eval env

theorem pick_eval (env : ProverEnvironment Host) (bits : Vector Wire 254) (m : ℕ) :
    Witgen.FExpr.eval { env := env } (pick bits m) = picked env.toEnvironment bits m := by
  induction m with
  | zero => rfl
  | succ i ih =>
    simp only [pick, Witgen.FExpr.eval, Witgen.BExpr.eval, picked, ih]
    congr 1
    apply propext
    exact @decide_eq_true_iff _ (FiniteField.instDecidableEq _ _)

theorem pick_safe {n : ℕ} {bits : Vector Wire 254} (m : ℕ)
    (hb : ∀ i : Fin 254, Access.Reads n bits[i]) :
    Access.Safe n (Circuit.witnessField (pick bits m)) Access.Reads := by
  refine Access.witnessSafe _ fun k hk e e' he => ?_
  rw [Witgen.WitgenIR.eval_ofFExpr, Witgen.WitgenIR.eval_ofFExpr, pick_eval, pick_eval]
  suffices hh : picked e.toEnvironment bits m = picked e'.toEnvironment bits m by rw [hh]
  induction m with
  | zero => rfl
  | succ i ih =>
    have h := Access.readsLater (diff_reads hb i) hk e e' he
    change (diff bits i).eval e.toEnvironment = (diff bits i).eval e'.toEnvironment at h
    rw [picked, picked, ih, h]

theorem pick_sound (env : Environment Host) (bits : Vector Wire 254) (m : ℕ) :
    soundJudge env (Circuit.witnessField (pick bits m)) (fun _ => True) := by
  intro n h
  simp only [circuit_norm] at h ⊢

theorem pick_complete (env : ProverEnvironment Host) (bits : Vector Wire 254) (m : ℕ) :
    completeJudge env (Circuit.witnessField (pick bits m))
      (fun t => t.eval env.toEnvironment = picked env.toEnvironment bits m) := by
  intro n h
  simp only [circuit_norm] at h ⊢
  exact h.trans (pick_eval env bits m)

theorem prefix_next (x i : ℕ) : topValue x (i+1) = topValue x i / 2 ^ 16 := by
  unfold topValue
  rw [Nat.mul_succ, pow_add, Nat.div_div_eq_div_mul]

theorem prefix_le (v : ℕ) (hv : v < q) (i : ℕ) : topValue v i ≤ topValue q i :=
  Nat.div_le_div_right hv.le

theorem prefix_below (x i : ℕ) : topValue x i ≤ x := Nat.div_le_self _ _

private theorem equal_prefix {x i : ℕ} (hx : x < q)
    (he : (topValue q i : Host) - topValue x i = 0) : topValue x i = topValue q i := by
  have hq : q < scalarPrime := by decide
  have h := congrArg ZMod.val (sub_eq_zero.mp he)
  rw [ZMod.val_natCast_of_lt ((prefix_below q i).trans_lt hq),
      ZMod.val_natCast_of_lt ((prefix_below x i).trans_lt (hx.trans hq))] at h
  exact h.symm

theorem picked_spec {env : Environment Host} {bits : Vector Wire 254} {v : Host}
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v)
    (hx : v.val < q) (m : ℕ) (hm : m ≤ 16) (hpre : topValue v.val m = topValue q m) :
    ((picked env bits m - 1).val < 2 ^ 16) ∧
      ∃ i < m, (diff bits i).eval env = picked env bits m := by
  induction m with
  | zero =>
    simp only [topValue, Nat.mul_zero, pow_zero, Nat.div_one] at hpre
    omega
  | succ i ih =>
    have hd := diff_eval hv hb i (by omega)
    rw [picked]
    split
    · rename_i hz
      have h := ih (by omega) (equal_prefix hx (hd.symm.trans hz))
      obtain ⟨hw,j,hj,he⟩ := h
      exact ⟨hw,j,by omega,he⟩
    · rename_i hn
      refine ⟨?_, i, by omega, rfl⟩
      have hle := prefix_le v.val hx i
      have hlt : topValue v.val i < topValue q i := by
        by_contra h
        have he : topValue v.val i = topValue q i := by omega
        exact hn (by rw [hd, he, sub_self])
      rw [prefix_next, prefix_next] at hpre
      have hbnd : topValue q i - topValue v.val i - 1 < 2 ^ 16 := by omega
      rw [hd, ← Nat.cast_sub hle, ← Nat.cast_one (R := Host), ← Nat.cast_sub (by omega : 1 ≤ topValue q i - topValue v.val i)]
      rw [ZMod.val_natCast_of_lt (hbnd.trans (by decide))]
      exact hbnd


theorem root_lt {env : Environment Host} {bits : Vector Wire 254} {v t : Host}
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v)
    (ht : (t-1).val < 2 ^ 16) (i : ℕ) (hi : i < 16)
    (he : (diff bits i).eval env = t) : v.val < q := by
  have ht' : (((t-1).val + 1 : ℕ) : Host) = t := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    ring
  rw [diff_eval hv hb i hi] at he
  have hc : (topValue q i : Host) = ↑(topValue v.val i + ((t-1).val + 1)) := by
    rw [Nat.cast_add, ht', ← he]
    ring
  have hv' := prefix_below v.val i
  have hm : 2 ^ 254 + 2 ^ 16 < scalarPrime := by decide
  have hbnd : topValue v.val i + ((t-1).val + 1) < scalarPrime := by omega
  have hh := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt ((prefix_below q i).trans_lt (by decide : q < scalarPrime)),
    ZMod.val_natCast_of_lt hbnd] at hh
  by_contra hn
  have h : topValue q i ≤ topValue v.val i := Nat.div_le_div_right (Nat.le_of_not_gt hn)
  omega

def assertRoot (f : ℕ → Wire) : ℕ → Wire → Circuit Host Unit
  | 0, seed => seed * f 0 === constWire 0
  | m + 1, seed => do
    let z ← mulWire16 seed (f (m+1))
    assertRoot f m z

instance rootCost (f : ℕ → Wire) (m : ℕ) (seed : Wire) :
    Cost.HasCost (assertRoot f m seed) ⟨m, m+1⟩ := by
  induction m generalizing seed with
  | zero => unfold assertRoot; infer_instance
  | succ m ih =>
    unfold assertRoot
    have h := CostIs.bind (mulWire16Cost seed (f (m+1))).count (fun z => (ih z).count)
    constructor
    intro n
    rw [h n]
    change (⟨1+m, 1+(m+1)⟩ : Count) = ⟨m+1, m+1+1⟩
    rw [Nat.add_comm 1 m, Nat.add_comm 1 (m+1)]

instance rootMeta (f : ℕ → Wire) (m : ℕ) (seed : Wire) : Metadata.Facts (assertRoot f m seed) := by
  induction m generalizing seed with
  | zero => unfold assertRoot; infer_instance
  | succ m ih =>
    unfold assertRoot
    exact @Metadata.bindMetadata _ _ _ _ (mulWire16Meta seed (f (m+1))) ih

theorem root_checked {aff : Prop} (f : ℕ → Wire) (m : ℕ) (seed : Wire)
    (hf : aff → ∀ i, Affine (f i)) (hs : aff → Affine seed) :
    Shape.Checked aff (assertRoot f m seed) (fun _ => True) := by
  induction m generalizing seed with
  | zero =>
    unfold assertRoot
    exact Shape.eq_checked _ _ fun h => BigIntShape.isR1CSRow_mul_sub (hs h) (hf h 0) (Affine.const _)
  | succ m ih =>
    unfold assertRoot
    apply Shape.Checked.bind (mulWire16_checked _ _ hs (fun h => hf h (m+1)))
    exact ih

theorem root_safe {n : ℕ} {f : ℕ → Wire} (m : ℕ) {seed : Wire}
    (hf : ∀ i, Access.Reads n (f i)) (hs : Access.Reads n seed) :
    Access.Safe n (assertRoot f m seed) (fun _ _ => True) := by
  induction m generalizing n seed with
  | zero =>
    unfold assertRoot
    exact Access.equalitySafe _ _
  | succ m ih =>
    unfold assertRoot
    apply Access.Safe.bind (mulWire16_safe hs (hf (m+1)))
    exact fun _ hk _ hz => ih (fun i => Access.readsLater (hf i) hk) hz

theorem root_sound (env : Environment Host) (f : ℕ → Wire) (m : ℕ) (seed : Wire) :
    soundJudge env (assertRoot f m seed)
      (fun _ => seed.eval env = 0 ∨ ∃ i ≤ m, (f i).eval env = 0) := by
  induction m generalizing seed with
  | zero =>
    unfold assertRoot
    apply soundJudge.weaken (eq_sound env _ _)
    intro _ h
    simpa only [circuit_norm, constWire, Nat.cast_zero, mul_eq_zero,
      Nat.le_zero, exists_eq_left] using h
  | succ m ih =>
    unfold assertRoot
    apply soundJudge.bind (mulWire16_sound env _ _)
    intro z hz
    apply soundJudge.weaken (ih z)
    intro _ h
    rcases h with h|⟨i,hi,he⟩
    · rw [hz, mul_eq_zero] at h
      exact h.imp_right fun h => ⟨m+1,le_rfl,h⟩
    · exact Or.inr ⟨i,by omega,he⟩

theorem root_complete (env : ProverEnvironment Host) (f : ℕ → Wire) (m : ℕ) (seed : Wire)
    (h : seed.eval env.toEnvironment = 0 ∨ ∃ i ≤ m, (f i).eval env.toEnvironment = 0) :
    completeJudge env (assertRoot f m seed) (fun _ => True) := by
  induction m generalizing seed with
  | zero =>
    unfold assertRoot
    apply eq_complete
    simpa only [circuit_norm, constWire, Nat.cast_zero, mul_eq_zero,
      Nat.le_zero, exists_eq_left] using h
  | succ m ih =>
    unfold assertRoot
    apply completeJudge.bind (mulWire16_complete env _ _)
    intro z hz
    apply ih
    rw [hz, mul_eq_zero]
    rcases h with h|⟨i,hi,he⟩
    · exact Or.inl (Or.inl h)
    · by_cases hh : i = m+1
      · exact Or.inl (Or.inr (hh ▸ he))
      · exact Or.inr ⟨i,by omega,he⟩


def canonical (bits : Vector Wire 254) : Circuit Host Unit := do
  let t ← Circuit.witnessField (pick bits 16)
  let _ ← compactBits 16 (by decide) (t - constWire 1)
  assertRoot (fun i => diff bits i - t) 14 (diff bits 15 - t)

instance canonicalCost (bits : Vector Wire 254) : Cost.HasCost (canonical bits) ⟨30,31⟩ := by
  unfold canonical
  infer_instance

instance canonicalMeta (bits : Vector Wire 254) : Metadata.Facts (canonical bits) := by
  unfold canonical
  infer_instance

theorem canonical_checked {aff : Prop} (bits : Vector Wire 254)
    (hb : aff → ∀ i : Fin 254, Affine bits[i]) :
    Shape.Checked aff (canonical bits) (fun _ => True) := by
  unfold canonical
  apply Shape.Checked.bind (Shape.witnessField_checked _)
  intro t ht
  apply Shape.Checked.bind (compactBits_checked _ _ _ (fun h => (ht h).sub (Affine.const _)))
  intro _ _
  exact root_checked _ _ _ (fun h i => (diff_affine (hb h) i).sub (ht h))
    (fun h => (diff_affine (hb h) 15).sub (ht h))

theorem canonical_safe {n : ℕ} {bits : Vector Wire 254}
    (hb : ∀ i : Fin 254, Access.Reads n bits[i]) :
    Access.Safe n (canonical bits) (fun _ _ => True) := by
  unfold canonical
  apply Access.Safe.bind (pick_safe 16 hb)
  intro k hk t ht
  apply Access.Safe.bind (compactBits_safe _ _ (Access.minus ht (Access.constReads _ _)))
  intro j hj _ _
  have hdiff : ∀ i, Access.Reads j (diff bits i - t) :=
    fun i => Access.minus (Access.readsLater (diff_reads hb i) (hk.trans hj)) (Access.readsLater ht hj)
  exact root_safe _ hdiff (hdiff 15)

theorem canonical_sound (env : Environment Host) {bits : Vector Wire 254} {v : Host}
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v) :
    soundJudge env (canonical bits) (fun _ => v.val < q) := by
  unfold canonical
  apply soundJudge.bind (pick_sound env bits 16)
  intro t _
  apply soundJudge.bind (compactBits_sound env 16 (by decide) _)
  intro _ hr
  have ht : (t.eval env - 1).val < 2 ^ 16 := by simpa only [circuit_norm, constWire, Nat.cast_one] using hr.1
  apply soundJudge.weaken (root_sound env _ _ _)
  intro _ h
  simp only [circuit_norm, sub_eq_zero] at h
  rcases h with h|⟨i,hi,he⟩
  · exact root_lt hv hb ht 15 (by decide) h
  · exact root_lt hv hb ht i (by omega) he

theorem canonical_complete (env : ProverEnvironment Host) {bits : Vector Wire 254} {v : Host}
    (hv : v.val < 2 ^ 254)
    (hb : bits.map (Expression.eval env.toEnvironment) = Utils.Bits.fieldToBits 254 v)
    (hx : v.val < q) :
    completeJudge env (canonical bits) (fun _ => True) := by
  have hp : topValue v.val 16 = topValue q 16 := by
    unfold topValue
    rw [Nat.div_eq_of_lt (show v.val < 2^(16*16) from hv.trans (by decide)),
      Nat.div_eq_of_lt (show q < 2^(16*16) by decide)]
  obtain ⟨hr,i,hi,he⟩ := picked_spec hv hb hx 16 le_rfl hp
  unfold canonical
  apply completeJudge.bind (pick_complete env bits 16)
  intro t h
  apply completeJudge.bind (compactBits_complete env 16 (by decide) _ (by
    simpa only [circuit_norm, constWire, Nat.cast_one,h] using hr))
  intro _ _
  apply root_complete
  simp only [circuit_norm, sub_eq_zero,h]
  by_cases hi' : i = 15
  · exact Or.inl (hi' ▸ he)
  · exact Or.inr ⟨i, by omega, he⟩


theorem lam_lt_sound (env : Environment Host) {lam : Lam} {v : ℕ}
    (hl : LamAt env lam v) : soundJudge env (canonical lam.2) (fun _ => v < q) := by
  obtain ⟨_,a,rfl,hv,hb⟩ := hl
  exact canonical_sound env hv hb

theorem lam_lt_complete (env : ProverEnvironment Host) {lam : Lam} {v : ℕ}
    (hl : LamAt env.toEnvironment lam v) (hx : v < q) :
    completeJudge env (canonical lam.2) (fun _ => True) := by
  obtain ⟨_,a,rfl,hv,hb⟩ := hl
  exact canonical_complete env hv hb hx

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.ChunkCompare
