import Solution.BabyJubJubScalarMulFixedBaseBLS12381.CompactBits

/-! Core 4-limb `(66, 66, 66, 56/62)` representation and 2-carry mod-`2^264` CRT primitives
for Deferred-y Montgomery BabyJubJub scalar multiplication over BLS12-381 Fr. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore

abbrev Limb4 := Wire × Wire × Wire × Wire
abbrev H2 := Wire × Wire

def pack4 (x : Limb4) : Wire :=
  x.1 + constWire (2 ^ 66) * x.2.1 + constWire (2 ^ 132) * x.2.2.1 + constWire (2 ^ 198) * x.2.2.2

def pack2 (y : H2) : Wire :=
  y.1 + constWire (2 ^ 132) * y.2

def constLimb4 (n : ℕ) : Limb4 :=
  (constWire (n % 2 ^ 66),
   constWire ((n / 2 ^ 66) % 2 ^ 66),
   constWire ((n / 2 ^ 132) % 2 ^ 66),
   constWire (n / 2 ^ 198))

def constH2 (n : ℕ) : H2 :=
  (constWire (n % 2 ^ 132), constWire (n / 2 ^ 132))

def Limb4At (env : Environment Host) (x : Limb4) (v : ℕ) : Prop :=
  (x.1.eval env).val < 2 ^ 66 ∧
  (x.2.1.eval env).val < 2 ^ 66 ∧
  (x.2.2.1.eval env).val < 2 ^ 66 ∧
  (x.2.2.2.eval env).val < 2 ^ 56 ∧
  (x.1.eval env).val + 2 ^ 66 * (x.2.1.eval env).val +
    2 ^ 132 * (x.2.2.1.eval env).val + 2 ^ 198 * (x.2.2.2.eval env).val = v

def Limb4AtWide (env : Environment Host) (x : Limb4) (v : ℕ) : Prop :=
  (x.1.eval env).val < 2 ^ 66 ∧
  (x.2.1.eval env).val < 2 ^ 66 ∧
  (x.2.2.1.eval env).val < 2 ^ 66 ∧
  (x.2.2.2.eval env).val < 2 ^ 62 ∧
  (x.1.eval env).val + 2 ^ 66 * (x.2.1.eval env).val +
    2 ^ 132 * (x.2.2.1.eval env).val + 2 ^ 198 * (x.2.2.2.eval env).val = v

def H2AtSigned (env : Environment Host) (y : H2) (v : ℤ) : Prop :=
  ∃ lo hi : ℤ, |lo| < 2 ^ 132 ∧ |hi| < 2 ^ 122 ∧
    lo + (2 ^ 132 : ℤ) * hi = v ∧
    y.1.eval env = (lo : Host) ∧ y.2.eval env = (hi : Host)

def Limb4Affine (x : Limb4) : Prop :=
  Affine x.1 ∧ Affine x.2.1 ∧ Affine x.2.2.1 ∧ Affine x.2.2.2

def H2Affine (y : H2) : Prop :=
  Affine y.1 ∧ Affine y.2

def Limb4Reads (n : ℕ) (x : Limb4) : Prop :=
  Access.Reads n x.1 ∧ Access.Reads n x.2.1 ∧ Access.Reads n x.2.2.1 ∧ Access.Reads n x.2.2.2

def H2Reads (n : ℕ) (y : H2) : Prop :=
  Access.Reads n y.1 ∧ Access.Reads n y.2

theorem Limb4Reads_later {n k : ℕ} {x : Limb4} (hx : Limb4Reads n x) (hk : n ≤ k) :
    Limb4Reads k x :=
  ⟨Access.readsLater hx.1 hk, Access.readsLater hx.2.1 hk,
   Access.readsLater hx.2.2.1 hk, Access.readsLater hx.2.2.2 hk⟩

theorem H2Reads_later {n k : ℕ} {y : H2} (hy : H2Reads n y) (hk : n ≤ k) :
    H2Reads k y :=
  ⟨Access.readsLater hy.1 hk, Access.readsLater hy.2 hk⟩

theorem constLimb4_affine (n : ℕ) : Limb4Affine (constLimb4 n) :=
  ⟨Affine.const _, Affine.const _, Affine.const _, Affine.const _⟩

theorem constLimb4_reads (k n : ℕ) : Limb4Reads k (constLimb4 n) :=
  ⟨Access.constReads k _, Access.constReads k _, Access.constReads k _, Access.constReads k _⟩

theorem pack4_affine (x : Limb4) (hx : Limb4Affine x) : Affine (pack4 x) :=
  ((hx.1.add (hx.2.1.fconst_mul _)).add
    (hx.2.2.1.fconst_mul _)).add (hx.2.2.2.fconst_mul _)

theorem pack2_affine (y : H2) (hy : H2Affine y) : Affine (pack2 y) :=
  hy.1.add (hy.2.fconst_mul _)

theorem pack4_reads {n : ℕ} {x : Limb4} (hx : Limb4Reads n x) : Access.Reads n (pack4 x) :=
  Access.plus (Access.plus (Access.plus hx.1 (Access.times (Access.constReads n _) hx.2.1))
    (Access.times (Access.constReads n _) hx.2.2.1)) (Access.times (Access.constReads n _) hx.2.2.2)

theorem pack2_reads {n : ℕ} {y : H2} (hy : H2Reads n y) : Access.Reads n (pack2 y) :=
  Access.plus hy.1 (Access.times (Access.constReads n _) hy.2)

theorem Limb4At.lt {env : Environment Host} {x : Limb4} {v : ℕ} (hx : Limb4At env x v) :
    v < 2 ^ 254 := by
  obtain ⟨h0, h1, h2, h3, hv⟩ := hx
  omega

theorem Limb4AtWide.lt {env : Environment Host} {x : Limb4} {v : ℕ} (hx : Limb4AtWide env x v) :
    v < 2 ^ 260 := by
  obtain ⟨h0, h1, h2, h3, hv⟩ := hx
  omega

theorem constLimb4_at (env : Environment Host) (n : ℕ) (hn : n < 2 ^ 254) :
    Limb4At env (constLimb4 n) n := by
  unfold Limb4At constLimb4 constWire
  have hm0 : n % 2 ^ 66 < scalarPrime := lt_trans (Nat.mod_lt _ (by norm_num)) (by decide)
  have hm1 : (n / 2 ^ 66) % 2 ^ 66 < scalarPrime := lt_trans (Nat.mod_lt _ (by norm_num)) (by decide)
  have hm2 : (n / 2 ^ 132) % 2 ^ 66 < scalarPrime := lt_trans (Nat.mod_lt _ (by norm_num)) (by decide)
  have hm3 : n / 2 ^ 198 < scalarPrime := by
    have : n / 2 ^ 198 < 2 ^ 56 := by omega
    exact lt_trans this (by decide)
  simp only [Expression.eval, ZMod.val_natCast, Nat.mod_eq_of_lt hm0, Nat.mod_eq_of_lt hm1,
    Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
  refine ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
    by omega, by omega⟩

theorem constH2_atSigned (env : Environment Host) (n : ℕ) (hn : n < 2 ^ 254) :
    H2AtSigned env (constH2 n) (n : ℤ) := by
  refine ⟨((n % 2 ^ 132 : ℕ) : ℤ), ((n / 2 ^ 132 : ℕ) : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast Nat.mod_lt n (by norm_num : 0 < 2 ^ 132)
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    have : n / 2 ^ 132 < 2 ^ 122 := by omega
    exact_mod_cast this
  · norm_cast; omega
  · unfold constH2 constWire; simp only [circuit_norm, Int.cast_natCast]
  · unfold constH2 constWire; simp only [circuit_norm, Int.cast_natCast]

theorem pack4_eval_of_at (env : Environment Host) (x : Limb4) (v : ℕ) (hx : Limb4At env x v) :
    (pack4 x).eval env = (v : Host) := by
  obtain ⟨_, _, _, _, hv⟩ := hx
  rw [← hv]
  unfold pack4 constWire
  simp only [Expression.eval, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_zmod_val]

theorem pack4_eval_of_atWide (env : Environment Host) (x : Limb4) (v : ℕ) (hx : Limb4AtWide env x v) :
    (pack4 x).eval env = (v : Host) := by
  obtain ⟨_, _, _, _, hv⟩ := hx
  rw [← hv]
  unfold pack4 constWire
  simp only [Expression.eval, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_zmod_val]

theorem pack2_eval_of_atSigned (env : Environment Host) (y : H2) (v : ℤ) (hy : H2AtSigned env y v) :
    (pack2 y).eval env = (v : Host) := by
  obtain ⟨lo, hi, _, _, hv, h1, h2⟩ := hy
  rw [← hv]
  unfold pack2 constWire
  simp only [Expression.eval, h1, h2]
  push_cast
  ring

/-! ### `unpack4`: decompose a 254-bit wire into `Limb4` `(66, 66, 66, 56)` -/

def unpack4 (x : Wire) : Circuit Host Limb4 := do
  let bits ← compactBits 254 (by decide) x
  return (bitsSum bits 0 66, bitsSum bits 66 66, bitsSum bits 132 66, bitsSum bits 198 56)

instance unpack4Cost (x : Wire) : Cost.HasCost (unpack4 x) ⟨253, 254⟩ := by
  unfold unpack4; infer_instance

instance unpack4Meta (x : Wire) : Metadata.Facts (unpack4 x) := by
  unfold unpack4; infer_instance

theorem unpack4_checked {aff : Prop} (x : Wire) (hx : aff → Affine x) :
    Shape.Checked aff (unpack4 x) Limb4Affine := by
  unfold unpack4
  apply Shape.Checked.bind (compactBits_checked 254 (by decide) x hx)
  intro bits hbits
  exact Shape.Checked.pure _ fun ha =>
    ⟨bitsSum_affine bits 0 66 (hbits ha),
     bitsSum_affine bits 66 66 (hbits ha),
     bitsSum_affine bits 132 66 (hbits ha),
     bitsSum_affine bits 198 56 (hbits ha)⟩

theorem unpack4_safe {n : Nat} {x : Wire} (hx : Access.Reads n x) :
    Access.Safe n (unpack4 x) Limb4Reads := by
  unfold unpack4
  apply Access.Safe.bind (compactBits_safe 254 (by decide) hx)
  intro k _ bits hbits
  exact Access.Safe.pure _ fun m hm =>
    ⟨bitsSum_reads bits 0 66 (fun i => Access.readsLater (hbits i) hm),
     bitsSum_reads bits 66 66 (fun i => Access.readsLater (hbits i) hm),
     bitsSum_reads bits 132 66 (fun i => Access.readsLater (hbits i) hm),
     bitsSum_reads bits 198 56 (fun i => Access.readsLater (hbits i) hm)⟩

theorem unpack4_sound (env : Environment Host) (x : Wire) :
    soundJudge env (unpack4 x) (fun out => Limb4At env out (x.eval env).val) := by
  unfold unpack4
  apply soundJudge.bind (compactBits_sound env 254 (by decide) x)
  intro bits ⟨hlt, hmap⟩
  apply soundJudge.pure
  have h0 := (bitsSum_eval env bits (x.eval env) hlt hmap 0 66 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env bits (x.eval env) hlt hmap 66 66 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env bits (x.eval env) hlt hmap 132 66 (by omega) (by decide)).1
  have h3 := (bitsSum_eval env bits (x.eval env) hlt hmap 198 56 (by omega) (by decide)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by norm_num)
  · rw [h1]; exact Nat.mod_lt _ (by norm_num)
  · rw [h2]; exact Nat.mod_lt _ (by norm_num)
  · rw [h3]; exact Nat.mod_lt _ (by norm_num)
  · rw [h0, h1, h2, h3]; omega

theorem unpack4_complete (env : ProverEnvironment Host) (x : Wire)
    (hx : (x.eval env.toEnvironment).val < 2 ^ 254) :
    completeJudge env (unpack4 x) (fun out => Limb4At env.toEnvironment out (x.eval env.toEnvironment).val) := by
  unfold unpack4
  apply completeJudge.bind (compactBits_complete env 254 (by decide) x hx)
  intro bits hmap
  apply completeJudge.pure
  have h0 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hmap 0 66 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hmap 66 66 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hmap 132 66 (by omega) (by decide)).1
  have h3 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hmap 198 56 (by omega) (by decide)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by norm_num)
  · rw [h1]; exact Nat.mod_lt _ (by norm_num)
  · rw [h2]; exact Nat.mod_lt _ (by norm_num)
  · rw [h3]; exact Nat.mod_lt _ (by norm_num)
  · rw [h0, h1, h2, h3]; omega

/-! ### `unpack4Wide`: decompose `(lo < 2^132, hi < 2^128)` into `Limb4` `(66, 66, 66, 62)` -/

def unpack4Wide (lo hi : Wire) : Circuit Host Limb4 := do
  let bLo ← compactBits 132 (by decide) lo
  let bHi ← compactBits 128 (by decide) hi
  return (bitsSum bLo 0 66, bitsSum bLo 66 66, bitsSum bHi 0 66, bitsSum bHi 66 62)

instance unpack4WideCost (lo hi : Wire) : Cost.HasCost (unpack4Wide lo hi) ⟨258, 260⟩ := by
  unfold unpack4Wide; infer_instance

instance unpack4WideMeta (lo hi : Wire) : Metadata.Facts (unpack4Wide lo hi) := by
  unfold unpack4Wide; infer_instance

theorem unpack4Wide_checked {aff : Prop} (lo hi : Wire) (hlo : aff → Affine lo) (hhi : aff → Affine hi) :
    Shape.Checked aff (unpack4Wide lo hi) Limb4Affine := by
  unfold unpack4Wide
  apply Shape.Checked.bind (compactBits_checked 132 (by decide) lo hlo)
  intro bLo hbLo
  apply Shape.Checked.bind (compactBits_checked 128 (by decide) hi hhi)
  intro bHi hbHi
  exact Shape.Checked.pure _ fun ha =>
    ⟨bitsSum_affine bLo 0 66 (hbLo ha),
     bitsSum_affine bLo 66 66 (hbLo ha),
     bitsSum_affine bHi 0 66 (hbHi ha),
     bitsSum_affine bHi 66 62 (hbHi ha)⟩

theorem unpack4Wide_safe {n : Nat} {lo hi : Wire}
    (hlo : Access.Reads n lo) (hhi : Access.Reads n hi) :
    Access.Safe n (unpack4Wide lo hi) Limb4Reads := by
  unfold unpack4Wide
  apply Access.Safe.bind (compactBits_safe 132 (by decide) hlo)
  intro k1 hk1 bLo hbLo
  apply Access.Safe.bind (compactBits_safe 128 (by decide) (Access.readsLater hhi hk1))
  intro k2 hk2 bHi hbHi
  exact Access.Safe.pure _ fun m hm =>
    ⟨bitsSum_reads bLo 0 66 (fun i => Access.readsLater (hbLo i) (le_trans hk2 hm)),
     bitsSum_reads bLo 66 66 (fun i => Access.readsLater (hbLo i) (le_trans hk2 hm)),
     bitsSum_reads bHi 0 66 (fun i => Access.readsLater (hbHi i) hm),
     bitsSum_reads bHi 66 62 (fun i => Access.readsLater (hbHi i) hm)⟩

theorem unpack4Wide_sound (env : Environment Host) (lo hi : Wire) :
    soundJudge env (unpack4Wide lo hi) (fun out =>
      Limb4AtWide env out ((lo.eval env).val + 2 ^ 132 * (hi.eval env).val)) := by
  unfold unpack4Wide
  apply soundJudge.bind (compactBits_sound env 132 (by decide) lo)
  intro bLo ⟨hltLo, hmapLo⟩
  apply soundJudge.bind (compactBits_sound env 128 (by decide) hi)
  intro bHi ⟨hltHi, hmapHi⟩
  apply soundJudge.pure
  have h0 := (bitsSum_eval env bLo (lo.eval env) hltLo hmapLo 0 66 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env bLo (lo.eval env) hltLo hmapLo 66 66 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env bHi (hi.eval env) hltHi hmapHi 0 66 (by omega) (by decide)).1
  have h3 := (bitsSum_eval env bHi (hi.eval env) hltHi hmapHi 66 62 (by omega) (by decide)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by norm_num)
  · rw [h1]; exact Nat.mod_lt _ (by norm_num)
  · rw [h2]; exact Nat.mod_lt _ (by norm_num)
  · rw [h3]; exact Nat.mod_lt _ (by norm_num)
  · rw [h0, h1, h2, h3]; omega

theorem unpack4Wide_complete (env : ProverEnvironment Host) (lo hi : Wire)
    (hlo : (lo.eval env.toEnvironment).val < 2 ^ 132)
    (hhi : (hi.eval env.toEnvironment).val < 2 ^ 128) :
    completeJudge env (unpack4Wide lo hi) (fun out =>
      Limb4AtWide env.toEnvironment out ((lo.eval env.toEnvironment).val + 2 ^ 132 * (hi.eval env.toEnvironment).val)) := by
  unfold unpack4Wide
  apply completeJudge.bind (compactBits_complete env 132 (by decide) lo hlo)
  intro bLo hmapLo
  apply completeJudge.bind (compactBits_complete env 128 (by decide) hi hhi)
  intro bHi hmapHi
  apply completeJudge.pure
  have h0 := (bitsSum_eval env.toEnvironment bLo (lo.eval env.toEnvironment) hlo hmapLo 0 66 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env.toEnvironment bLo (lo.eval env.toEnvironment) hlo hmapLo 66 66 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env.toEnvironment bHi (hi.eval env.toEnvironment) hhi hmapHi 0 66 (by omega) (by decide)).1
  have h3 := (bitsSum_eval env.toEnvironment bHi (hi.eval env.toEnvironment) hhi hmapHi 66 62 (by omega) (by decide)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by norm_num)
  · rw [h1]; exact Nat.mod_lt _ (by norm_num)
  · rw [h2]; exact Nat.mod_lt _ (by norm_num)
  · rw [h3]; exact Nat.mod_lt _ (by norm_num)
  · rw [h0, h1, h2, h3]; omega

/-! ### Canonical `< q` check on `Limb4` -/

def assertLtQ4 (x : Limb4) : Circuit Host Unit := do
  let _ ← compactBits 254 (by decide) (constWire (Baseline.q - 1) - pack4 x)
  return ()

instance assertLtQ4Cost (x : Limb4) : Cost.HasCost (assertLtQ4 x) ⟨253, 254⟩ := by
  unfold assertLtQ4; infer_instance

instance assertLtQ4Meta (x : Limb4) : Metadata.Facts (assertLtQ4 x) := by
  unfold assertLtQ4; infer_instance

theorem assertLtQ4_checked {aff : Prop} (x : Limb4) (hx : aff → Limb4Affine x) :
    Shape.Checked aff (assertLtQ4 x) (fun _ => True) := by
  unfold assertLtQ4
  apply Shape.Checked.bind (compactBits_checked 254 (by decide) _ (fun ha => (Affine.const _).sub (pack4_affine x (hx ha))))
  intro _ _
  exact Shape.Checked.pure _ fun _ => trivial

theorem assertLtQ4_safe {n : Nat} {x : Limb4} (hx : Limb4Reads n x) :
    Access.Safe n (assertLtQ4 x) (fun _ _ => True) := by
  unfold assertLtQ4
  apply Access.Safe.bind (compactBits_safe 254 (by decide) (Access.minus (Access.constReads n _) (pack4_reads hx)))
  intro _ _ _ _
  exact Access.Safe.pure _ fun _ _ => trivial

theorem assertLtQ4_sound (env : Environment Host) (x : Limb4) (v : ℕ) (hx : Limb4At env x v) :
    soundJudge env (assertLtQ4 x) (fun _ => v < Baseline.q) := by
  unfold assertLtQ4
  apply soundJudge.bind (compactBits_sound env 254 (by decide) (constWire (Baseline.q - 1) - pack4 x))
  intro _ ⟨hlt, _⟩
  apply soundJudge.pure
  have hpack := pack4_eval_of_at env x v hx
  have hvlt : v < 2 ^ 254 := hx.lt
  have hq_lt : Baseline.q - 1 < scalarPrime := by decide
  have hv_lt_p : v < scalarPrime := lt_trans hvlt (by decide)
  by_contra hge
  push Not at hge
  have hq_pos : 1 ≤ Baseline.q := by decide
  have hsub_eval : ((constWire (Baseline.q - 1) - pack4 x).eval env) =
      ((scalarPrime + (Baseline.q - 1) - v : ℕ) : Host) := by
    simp only [circuit_norm, constWire, hpack]
    conv_rhs => rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
  have hbig : scalarPrime + (Baseline.q - 1) - v < scalarPrime := by omega
  rw [hsub_eval, ZMod.val_natCast, Nat.mod_eq_of_lt hbig] at hlt
  have : 2 ^ 254 + 2 ^ 254 < scalarPrime + (Baseline.q - 1) := by decide
  omega

theorem assertLtQ4_complete (env : ProverEnvironment Host) (x : Limb4) (v : ℕ)
    (hx : Limb4At env.toEnvironment x v) (hv : v < Baseline.q) :
    completeJudge env (assertLtQ4 x) (fun _ => True) := by
  unfold assertLtQ4
  have hpack := pack4_eval_of_at env.toEnvironment x v hx
  have hsub : ((constWire (Baseline.q - 1) - pack4 x).eval env.toEnvironment).val < 2 ^ 254 := by
    have hq_pos : 1 ≤ Baseline.q := by decide
    have hev : (constWire (Baseline.q - 1) - pack4 x).eval env.toEnvironment =
        ((Baseline.q - 1 - v : ℕ) : Host) := by
      simp only [circuit_norm, constWire, hpack]
      conv_rhs => rw [Nat.cast_sub (by omega)]
    rw [hev, ZMod.val_natCast]
    have hlt : Baseline.q - 1 - v < 2 ^ 254 := by
      have : Baseline.q < 2 ^ 254 := by decide
      omega
    have hltp : Baseline.q - 1 - v < scalarPrime := lt_trans hlt (by decide)
    rw [Nat.mod_eq_of_lt hltp]
    exact hlt
  apply completeJudge.bind (compactBits_complete env 254 (by decide) _ hsub)
  intro _ _
  exact completeJudge.pure () trivial

/-! ### CRT Uniqueness mod `2^264 * scalarPrime` and 2-Carry Lifting -/

theorem int_eq_zero_of_zmod_and_abs {d : ℤ}
    (hz : (d : Host) = 0) (habs : |d| < (scalarPrime : ℤ)) : d = 0 := by
  have hdvd : (scalarPrime : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d scalarPrime).mp hz
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    have hp : (0 : ℤ) < scalarPrime := by decide
    have hmul : (scalarPrime : ℤ) * 1 ≤ (scalarPrime : ℤ) * |k| :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
    rw [mul_one, ← abs_of_pos hp, ← abs_mul, ← hk] at hmul
    rw [abs_of_pos hp] at hmul; linarith
  rw [hk, hk0, mul_zero]

theorem crt4_unique {d : ℤ}
    (habs : |d| < (2 ^ 264 : ℤ) * (scalarPrime : ℤ))
    (hp : (d : Host) = 0)
    (hb : ((2 ^ 264 : ℤ) ∣ d)) : d = 0 := by
  have hdvd_p : (scalarPrime : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d scalarPrime).mp hp
  have hcop : IsCoprime (2 ^ 264 : ℤ) (scalarPrime : ℤ) := by
    have hnat : Nat.Coprime (2 ^ 264) scalarPrime := by
      apply Nat.Coprime.pow_left
      exact Nat.Coprime.symm (by decide)
    exact_mod_cast hnat
  have hdvd : (2 ^ 264 : ℤ) * (scalarPrime : ℤ) ∣ d := hcop.mul_dvd hb hdvd_p
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
    have hpos : (0 : ℤ) < (2 ^ 264 : ℤ) * (scalarPrime : ℤ) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
    rw [mul_one, ← abs_of_pos hpos, ← abs_mul, ← hk] at hmul
    rw [abs_of_pos hpos] at hmul; linarith
  rw [hk, hk0, mul_zero]

theorem carry2_div_B4 {ch0 ch1 c0 c1 : ℤ}
    (heq0 : (ch0 : Host) = ((2 ^ 132 : ℤ) * c0 : ℤ))
    (heq1 : ((ch1 + c0 : ℤ) : Host) = ((2 ^ 132 : ℤ) * c1 : ℤ))
    (habs0 : |ch0 - (2 ^ 132 : ℤ) * c0| < (scalarPrime : ℤ))
    (habs1 : |ch1 + c0 - (2 ^ 132 : ℤ) * c1| < (scalarPrime : ℤ)) :
    (2 ^ 264 : ℤ) ∣ (ch0 + (2 ^ 132 : ℤ) * ch1) := by
  have hz0 : ch0 - (2 ^ 132 : ℤ) * c0 = 0 := by
    apply int_eq_zero_of_zmod_and_abs _ habs0
    push_cast; rw [heq0]; simp
  have hz1 : ch1 + c0 - (2 ^ 132 : ℤ) * c1 = 0 := by
    apply int_eq_zero_of_zmod_and_abs _ habs1
    rw [Int.cast_sub, heq1]; simp
  refine ⟨c1, ?_⟩
  have h264 : (2 ^ 264 : ℤ) = (2 ^ 132 : ℤ) * (2 ^ 132 : ℤ) := by rw [← pow_add]
  rw [h264]
  linarith

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core
