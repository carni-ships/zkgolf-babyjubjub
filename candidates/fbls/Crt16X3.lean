import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

/-! 16-limb `(16^15, 14)` squaring and `2^128` 2-carry verification for `FixedBaseBLS12381`,
cutting `montStep` from `check2Carry 70` (`140, 142`) to `check2Carry2_128 20 21` (`41, 43`). -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3

open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Core

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

structure Limb16 where
  l0 : Wire
  l1 : Wire
  l2 : Wire
  l3 : Wire
  l4 : Wire
  l5 : Wire
  l6 : Wire
  l7 : Wire
  l8 : Wire
  l9 : Wire
  l10 : Wire
  l11 : Wire
  l12 : Wire
  l13 : Wire
  l14 : Wire
  l15 : Wire

def Limb16At (env : Environment Host) (x : Limb16) (v : ℕ) : Prop :=
  (x.l0.eval env).val < 2 ^ 16 ∧
  (x.l1.eval env).val < 2 ^ 16 ∧
  (x.l2.eval env).val < 2 ^ 16 ∧
  (x.l3.eval env).val < 2 ^ 16 ∧
  (x.l4.eval env).val < 2 ^ 16 ∧
  (x.l5.eval env).val < 2 ^ 16 ∧
  (x.l6.eval env).val < 2 ^ 16 ∧
  (x.l7.eval env).val < 2 ^ 16 ∧
  (x.l8.eval env).val < 2 ^ 16 ∧
  (x.l9.eval env).val < 2 ^ 16 ∧
  (x.l10.eval env).val < 2 ^ 16 ∧
  (x.l11.eval env).val < 2 ^ 16 ∧
  (x.l12.eval env).val < 2 ^ 16 ∧
  (x.l13.eval env).val < 2 ^ 16 ∧
  (x.l14.eval env).val < 2 ^ 16 ∧
  (x.l15.eval env).val < 2 ^ 14 ∧
  (x.l0.eval env).val + 2 ^ 16 * (x.l1.eval env).val + 2 ^ 32 * (x.l2.eval env).val + 2 ^ 48 * (x.l3.eval env).val + 2 ^ 64 * (x.l4.eval env).val + 2 ^ 80 * (x.l5.eval env).val + 2 ^ 96 * (x.l6.eval env).val + 2 ^ 112 * (x.l7.eval env).val + 2 ^ 128 * (x.l8.eval env).val + 2 ^ 144 * (x.l9.eval env).val + 2 ^ 160 * (x.l10.eval env).val + 2 ^ 176 * (x.l11.eval env).val + 2 ^ 192 * (x.l12.eval env).val + 2 ^ 208 * (x.l13.eval env).val + 2 ^ 224 * (x.l14.eval env).val + 2 ^ 240 * (x.l15.eval env).val = v

def Limb16Affine (x : Limb16) : Prop :=
  Affine x.l0 ∧ Affine x.l1 ∧ Affine x.l2 ∧ Affine x.l3 ∧ Affine x.l4 ∧ Affine x.l5 ∧ Affine x.l6 ∧ Affine x.l7 ∧ Affine x.l8 ∧ Affine x.l9 ∧ Affine x.l10 ∧ Affine x.l11 ∧ Affine x.l12 ∧ Affine x.l13 ∧ Affine x.l14 ∧ Affine x.l15

def Limb16Reads (n : ℕ) (x : Limb16) : Prop :=
  Access.Reads n x.l0 ∧ Access.Reads n x.l1 ∧ Access.Reads n x.l2 ∧ Access.Reads n x.l3 ∧ Access.Reads n x.l4 ∧ Access.Reads n x.l5 ∧ Access.Reads n x.l6 ∧ Access.Reads n x.l7 ∧ Access.Reads n x.l8 ∧ Access.Reads n x.l9 ∧ Access.Reads n x.l10 ∧ Access.Reads n x.l11 ∧ Access.Reads n x.l12 ∧ Access.Reads n x.l13 ∧ Access.Reads n x.l14 ∧ Access.Reads n x.l15

theorem Limb16Reads_later {n k : ℕ} {x : Limb16} (hx : Limb16Reads n x) (hk : n ≤ k) :
    Limb16Reads k x :=
  ⟨Access.readsLater hx.1 hk, Access.readsLater hx.2.1 hk, Access.readsLater hx.2.2.1 hk, Access.readsLater hx.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk, Access.readsLater hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk⟩

theorem Limb16At.lt {env : Environment Host} {x : Limb16} {v : ℕ} (hx : Limb16At env x v) : v < 2 ^ 254 := by
  have hv := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h0 := hx.1
  have h1 := hx.2.1
  have h2 := hx.2.2.1
  have h3 := hx.2.2.2.1
  have h4 := hx.2.2.2.2.1
  have h5 := hx.2.2.2.2.2.1
  have h6 := hx.2.2.2.2.2.2.1
  have h7 := hx.2.2.2.2.2.2.2.1
  have h8 := hx.2.2.2.2.2.2.2.2.1
  have h9 := hx.2.2.2.2.2.2.2.2.2.1
  have h10 := hx.2.2.2.2.2.2.2.2.2.2.1
  have h11 := hx.2.2.2.2.2.2.2.2.2.2.2.1
  have h12 := hx.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h13 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h14 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h15 := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

def pack16 (x : Limb16) : Wire :=
  x.l0 + constWire (2 ^ 16) * x.l1 + constWire (2 ^ 32) * x.l2 + constWire (2 ^ 48) * x.l3 + constWire (2 ^ 64) * x.l4 + constWire (2 ^ 80) * x.l5 + constWire (2 ^ 96) * x.l6 + constWire (2 ^ 112) * x.l7 + constWire (2 ^ 128) * x.l8 + constWire (2 ^ 144) * x.l9 + constWire (2 ^ 160) * x.l10 + constWire (2 ^ 176) * x.l11 + constWire (2 ^ 192) * x.l12 + constWire (2 ^ 208) * x.l13 + constWire (2 ^ 224) * x.l14 + constWire (2 ^ 240) * x.l15

theorem pack16_affine (x : Limb16) (hx : Limb16Affine x) : Affine (pack16 x) := by
  unfold pack16
  repeat (first | apply Affine.add | apply Affine.fconst_mul | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2.1 | exact hx.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem pack16_reads {n : ℕ} (x : Limb16) (hx : Limb16Reads n x) : Access.Reads n (pack16 x) := by
  unfold pack16
  repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2.1 | exact hx.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem pack16_eval_of_at (env : Environment Host) (x : Limb16) (v : ℕ) (hx : Limb16At env x v) :
    (pack16 x).eval env = (v : Host) := by
  have hv := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hzv := congrArg (fun n : ℕ => (n : Host)) hv
  unfold pack16 constWire
  simp only [Expression.eval]
  push_cast at hzv ⊢
  simp only [ZMod.natCast_zmod_val] at hzv
  exact hzv

private def mkLimb16 (bits : Vector Wire 254) : Limb16 :=
  ⟨bitsSum bits 0 16, bitsSum bits 16 16, bitsSum bits 32 16, bitsSum bits 48 16, bitsSum bits 64 16, bitsSum bits 80 16, bitsSum bits 96 16, bitsSum bits 112 16, bitsSum bits 128 16, bitsSum bits 144 16, bitsSum bits 160 16, bitsSum bits 176 16, bitsSum bits 192 16, bitsSum bits 208 16, bitsSum bits 224 16, bitsSum bits 240 14⟩

private theorem mkLimb16_affine (bits : Vector Wire 254) (h : ∀ i : Fin 254, Affine bits[i]) : Limb16Affine (mkLimb16 bits) :=
  ⟨bitsSum_affine bits 0 16 h, bitsSum_affine bits 16 16 h, bitsSum_affine bits 32 16 h, bitsSum_affine bits 48 16 h, bitsSum_affine bits 64 16 h, bitsSum_affine bits 80 16 h, bitsSum_affine bits 96 16 h, bitsSum_affine bits 112 16 h, bitsSum_affine bits 128 16 h, bitsSum_affine bits 144 16 h, bitsSum_affine bits 160 16 h, bitsSum_affine bits 176 16 h, bitsSum_affine bits 192 16 h, bitsSum_affine bits 208 16 h, bitsSum_affine bits 224 16 h, bitsSum_affine bits 240 14 h⟩

private theorem mkLimb16_reads {k : ℕ} (bits : Vector Wire 254) (h : ∀ i : Fin 254, Access.Reads k bits[i]) : Limb16Reads k (mkLimb16 bits) :=
  ⟨bitsSum_reads bits 0 16 h, bitsSum_reads bits 16 16 h, bitsSum_reads bits 32 16 h, bitsSum_reads bits 48 16 h, bitsSum_reads bits 64 16 h, bitsSum_reads bits 80 16 h, bitsSum_reads bits 96 16 h, bitsSum_reads bits 112 16 h, bitsSum_reads bits 128 16 h, bitsSum_reads bits 144 16 h, bitsSum_reads bits 160 16 h, bitsSum_reads bits 176 16 h, bitsSum_reads bits 192 16 h, bitsSum_reads bits 208 16 h, bitsSum_reads bits 224 16 h, bitsSum_reads bits 240 14 h⟩

private theorem mkLimb16_at (env : Environment Host) (bits : Vector Wire 254) (v : Host)
    (hlt : v.val < 2 ^ 254) (hmap : Vector.map (Expression.eval env) bits = Utils.Bits.fieldToBits 254 v) :
    Limb16At env (mkLimb16 bits) v.val := by
  dsimp only [mkLimb16]
  have h0 := (bitsSum_eval env bits v hlt hmap 0 16 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env bits v hlt hmap 16 16 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env bits v hlt hmap 32 16 (by omega) (by decide)).1
  have h3 := (bitsSum_eval env bits v hlt hmap 48 16 (by omega) (by decide)).1
  have h4 := (bitsSum_eval env bits v hlt hmap 64 16 (by omega) (by decide)).1
  have h5 := (bitsSum_eval env bits v hlt hmap 80 16 (by omega) (by decide)).1
  have h6 := (bitsSum_eval env bits v hlt hmap 96 16 (by omega) (by decide)).1
  have h7 := (bitsSum_eval env bits v hlt hmap 112 16 (by omega) (by decide)).1
  have h8 := (bitsSum_eval env bits v hlt hmap 128 16 (by omega) (by decide)).1
  have h9 := (bitsSum_eval env bits v hlt hmap 144 16 (by omega) (by decide)).1
  have h10 := (bitsSum_eval env bits v hlt hmap 160 16 (by omega) (by decide)).1
  have h11 := (bitsSum_eval env bits v hlt hmap 176 16 (by omega) (by decide)).1
  have h12 := (bitsSum_eval env bits v hlt hmap 192 16 (by omega) (by decide)).1
  have h13 := (bitsSum_eval env bits v hlt hmap 208 16 (by omega) (by decide)).1
  have h14 := (bitsSum_eval env bits v hlt hmap 224 16 (by omega) (by decide)).1
  have h15 := (bitsSum_eval env bits v hlt hmap 240 14 (by omega) (by decide)).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by norm_num)
  · rw [h1]; exact Nat.mod_lt _ (by norm_num)
  · rw [h2]; exact Nat.mod_lt _ (by norm_num)
  · rw [h3]; exact Nat.mod_lt _ (by norm_num)
  · rw [h4]; exact Nat.mod_lt _ (by norm_num)
  · rw [h5]; exact Nat.mod_lt _ (by norm_num)
  · rw [h6]; exact Nat.mod_lt _ (by norm_num)
  · rw [h7]; exact Nat.mod_lt _ (by norm_num)
  · rw [h8]; exact Nat.mod_lt _ (by norm_num)
  · rw [h9]; exact Nat.mod_lt _ (by norm_num)
  · rw [h10]; exact Nat.mod_lt _ (by norm_num)
  · rw [h11]; exact Nat.mod_lt _ (by norm_num)
  · rw [h12]; exact Nat.mod_lt _ (by norm_num)
  · rw [h13]; exact Nat.mod_lt _ (by norm_num)
  · rw [h14]; exact Nat.mod_lt _ (by norm_num)
  · rw [h15]; exact Nat.mod_lt _ (by norm_num)
  · rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    have hd (k : ℕ) : v.val / 2 ^ k % 2 ^ 16 + 2 ^ 16 * (v.val / 2 ^ (k + 16)) = v.val / 2 ^ k := by
      have hdiv : v.val / 2 ^ (k + 16) = (v.val / 2 ^ k) / 2 ^ 16 := by
        rw [Nat.pow_add, Nat.div_div_eq_div_mul]
      have hdm := Nat.div_add_mod (v.val / 2 ^ k) (2 ^ 16)
      omega
    have htop : v.val / 2 ^ 240 % 2 ^ 14 = v.val / 2 ^ 240 := Nat.mod_eq_of_lt (by omega)
    rw [htop]
    have d14 := hd 224; have d13 := hd 208; have d12 := hd 192; have d11 := hd 176
    have d10 := hd 160; have d9 := hd 144; have d8 := hd 128; have d7 := hd 112
    have d6 := hd 96; have d5 := hd 80; have d4 := hd 64; have d3 := hd 48
    have d2 := hd 32; have d1 := hd 16; have d0 := hd 0
    simp only [Nat.pow_zero, Nat.div_one] at d0 ⊢
    linear_combination d0 + 2 ^ 16 * d1 + 2 ^ 32 * d2 + 2 ^ 48 * d3 + 2 ^ 64 * d4 +
      2 ^ 80 * d5 + 2 ^ 96 * d6 + 2 ^ 112 * d7 + 2 ^ 128 * d8 + 2 ^ 144 * d9 +
      2 ^ 160 * d10 + 2 ^ 176 * d11 + 2 ^ 192 * d12 + 2 ^ 208 * d13 + 2 ^ 224 * d14


private def mkLimb4 (bits : Vector Wire 254) : Limb4 :=
  (bitsSum bits 0 66, bitsSum bits 66 66, bitsSum bits 132 66, bitsSum bits 198 56)

private theorem mkLimb4_affine (bits : Vector Wire 254) (h : ∀ i : Fin 254, Affine bits[i]) :
    Limb4Affine (mkLimb4 bits) :=
  ⟨bitsSum_affine bits 0 66 h, bitsSum_affine bits 66 66 h,
   bitsSum_affine bits 132 66 h, bitsSum_affine bits 198 56 h⟩

private theorem mkLimb4_reads {k : ℕ} (bits : Vector Wire 254) (h : ∀ i : Fin 254, Access.Reads k bits[i]) :
    Limb4Reads k (mkLimb4 bits) :=
  ⟨bitsSum_reads bits 0 66 h, bitsSum_reads bits 66 66 h,
   bitsSum_reads bits 132 66 h, bitsSum_reads bits 198 56 h⟩

private theorem mkLimb4_at (env : Environment Host) (bits : Vector Wire 254) (v : Host)
    (hlt : v.val < 2 ^ 254) (hmap : Vector.map (Expression.eval env) bits = Utils.Bits.fieldToBits 254 v) :
    Limb4At env (mkLimb4 bits) v.val := by
  dsimp only [mkLimb4]
  have h0 := (bitsSum_eval env bits v hlt hmap 0 66 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env bits v hlt hmap 66 66 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env bits v hlt hmap 132 66 (by omega) (by decide)).1
  have h3 := (bitsSum_eval env bits v hlt hmap 198 56 (by omega) (by decide)).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by norm_num)
  · rw [h1]; exact Nat.mod_lt _ (by norm_num)
  · rw [h2]; exact Nat.mod_lt _ (by norm_num)
  · rw [h3]; exact Nat.mod_lt _ (by norm_num)
  · rw [h0, h1, h2, h3]; omega

abbrev Lam := Limb16 × Vector Wire 254

def LamAffine (x : Lam) : Prop := Limb16Affine x.1 ∧ ∀ i : Fin 254, Affine x.2[i]
def LamReads (n : ℕ) (x : Lam) : Prop := Limb16Reads n x.1 ∧ ∀ i : Fin 254, Access.Reads n x.2[i]

theorem LamReads_later {n k : ℕ} {x : Lam} (h : LamReads n x) (hk : n ≤ k) : LamReads k x :=
  ⟨Limb16Reads_later h.1 hk, fun i => Access.readsLater (h.2 i) hk⟩

def LamAt (env : Environment Host) (x : Lam) (v : ℕ) : Prop :=
  Limb16At env x.1 v ∧ ∃ a : Host, a.val = v ∧ a.val < 2 ^ 254 ∧
    x.2.map (Expression.eval env) = Utils.Bits.fieldToBits 254 a

def unpack4_16 (x : Wire) : Circuit Host (Limb4 × Lam) := do
  let bits ← compactBits 254 (by decide) x
  return (mkLimb4 bits, mkLimb16 bits, bits)

instance unpack4_16Cost (x : Wire) : Cost.HasCost (unpack4_16 x) ⟨253, 254⟩ := by
  unfold unpack4_16; infer_instance

instance unpack4_16Meta (x : Wire) : Metadata.Facts (unpack4_16 x) := by
  unfold unpack4_16; infer_instance

theorem unpack4_16_checked {aff : Prop} (x : Wire) (hx : aff → Affine x) :
    Shape.Checked aff (unpack4_16 x) (fun out => Limb4Affine out.1 ∧ LamAffine out.2) := by
  unfold unpack4_16
  apply Shape.Checked.bind (compactBits_checked 254 (by decide) x hx)
  intro bits hbits
  exact Shape.Checked.pure _ fun ha => ⟨mkLimb4_affine bits (hbits ha), mkLimb16_affine bits (hbits ha), hbits ha⟩

theorem unpack4_16_safe {n : Nat} {x : Wire} (hx : Access.Reads n x) :
    Access.Safe n (unpack4_16 x) (fun m out => Limb4Reads m out.1 ∧ LamReads m out.2) := by
  unfold unpack4_16
  apply Access.Safe.bind (compactBits_safe 254 (by decide) hx)
  intro k _ bits hbits
  exact Access.Safe.pure _ fun m hm => ⟨mkLimb4_reads bits (fun i => Access.readsLater (hbits i) hm), mkLimb16_reads bits (fun i => Access.readsLater (hbits i) hm), fun i => Access.readsLater (hbits i) hm⟩

theorem unpack4_16_sound (env : Environment Host) (x : Wire) :
    soundJudge env (unpack4_16 x) (fun out => Limb4At env out.1 (x.eval env).val ∧ LamAt env out.2 (x.eval env).val) := by
  unfold unpack4_16
  apply soundJudge.bind (compactBits_sound env 254 (by decide) x)
  intro bits ⟨hlt, hmap⟩
  exact soundJudge.pure _ ⟨mkLimb4_at env bits (x.eval env) hlt hmap, mkLimb16_at env bits (x.eval env) hlt hmap, x.eval env, rfl, hlt, hmap⟩

theorem unpack4_16_complete (env : ProverEnvironment Host) (x : Wire)
    (hx : (x.eval env.toEnvironment).val < 2 ^ 254) :
    completeJudge env (unpack4_16 x) (fun out => Limb4At env.toEnvironment out.1 (x.eval env.toEnvironment).val ∧ LamAt env.toEnvironment out.2 (x.eval env.toEnvironment).val) := by
  unfold unpack4_16
  apply completeJudge.bind (compactBits_complete env 254 (by decide) x hx)
  intro bits hmap
  exact completeJudge.pure _ ⟨mkLimb4_at env.toEnvironment bits (x.eval env.toEnvironment) hx hmap, mkLimb16_at env.toEnvironment bits (x.eval env.toEnvironment) hx hmap, x.eval env.toEnvironment, rfl, hx, hmap⟩

def mulWire16 (a b : Wire) : Circuit Host Wire := do
  let m ← Circuit.witnessField (.expr (a * b))
  a * b === m
  return m

instance mulWire16Cost (a b : Wire) : Cost.HasCost (mulWire16 a b) ⟨1, 1⟩ := by
  unfold mulWire16; infer_instance

instance mulWire16Meta (a b : Wire) : Metadata.Facts (mulWire16 a b) := by
  unfold mulWire16; infer_instance

theorem mulWire16_checked {aff : Prop} (a b : Wire) (ha : aff → Affine a) (hb : aff → Affine b) :
    Shape.Checked aff (mulWire16 a b) Affine := by
  unfold mulWire16
  apply Shape.Checked.bind (Shape.witnessField_checked _)
  intro m hm
  apply Shape.Checked.bind (Shape.eq_checked _ _ fun h =>
    BigIntShape.isR1CSRow_mul_sub (ha h) (hb h) (hm h))
  intro _ _
  exact Shape.Checked.pure _ hm

theorem mulWire16_safe {n : Nat} {a b : Wire} (ha : Access.Reads n a) (hb : Access.Reads n b) :
    Access.Safe n (mulWire16 a b) Access.Reads := by
  unfold mulWire16
  apply Access.Safe.bind (Access.exprSafe (Access.times ha hb))
  intro k _ m hm
  apply Access.Safe.bind (Access.equalitySafe _ _)
  intro k' hk' _ _
  exact Access.Safe.pure _ fun _ h => Access.readsLater hm (hk'.trans h)

theorem mulWire16_sound (env : Environment Host) (a b : Wire) :
    soundJudge env (mulWire16 a b) (fun m => m.eval env = a.eval env * b.eval env) := by
  unfold mulWire16
  apply soundJudge.bind (witnessExpr_sound env _)
  intro m _
  apply soundJudge.bind (eq_sound env _ _)
  intro _ heq
  exact soundJudge.pure m (by simpa [Expression.eval] using heq.symm)

theorem mulWire16_complete (env : ProverEnvironment Host) (a b : Wire) :
    completeJudge env (mulWire16 a b) (fun m => m.eval env.toEnvironment = a.eval env.toEnvironment * b.eval env.toEnvironment) := by
  unfold mulWire16
  apply completeJudge.bind (witnessExpr_complete env _)
  intro m hm
  apply completeJudge.bind (eq_complete env _ _ (by simpa [Expression.eval] using hm.symm))
  intro _ _
  exact completeJudge.pure m (by simpa [Expression.eval] using hm)
def unpack16 (x : Wire) : Circuit Host Limb16 := do
  let bits ← compactBits 254 (by decide) x
  return mkLimb16 bits

instance unpack16Cost (x : Wire) : Cost.HasCost (unpack16 x) ⟨253, 254⟩ := by
  unfold unpack16; infer_instance

instance unpack16Meta (x : Wire) : Metadata.Facts (unpack16 x) := by
  unfold unpack16; infer_instance

theorem unpack16_checked {aff : Prop} (x : Wire) (hx : aff → Affine x) :
    Shape.Checked aff (unpack16 x) Limb16Affine := by
  unfold unpack16
  apply Shape.Checked.bind (compactBits_checked 254 (by decide) x hx)
  intro bits hbits
  exact Shape.Checked.pure _ fun ha => mkLimb16_affine bits (hbits ha)

theorem unpack16_safe {n : Nat} {x : Wire} (hx : Access.Reads n x) :
    Access.Safe n (unpack16 x) Limb16Reads := by
  unfold unpack16
  apply Access.Safe.bind (compactBits_safe 254 (by decide) hx)
  intro k _ bits hbits
  exact Access.Safe.pure _ fun m hm => mkLimb16_reads bits (fun i => Access.readsLater (hbits i) hm)

theorem unpack16_sound (env : Environment Host) (x : Wire) :
    soundJudge env (unpack16 x) (fun out => Limb16At env out (x.eval env).val) := by
  unfold unpack16
  apply soundJudge.bind (compactBits_sound env 254 (by decide) x)
  intro bits ⟨hlt, hmap⟩
  exact soundJudge.pure _ (mkLimb16_at env bits (x.eval env) hlt hmap)

theorem unpack16_complete (env : ProverEnvironment Host) (x : Wire)
    (hx : (x.eval env.toEnvironment).val < 2 ^ 254) :
    completeJudge env (unpack16 x) (fun out => Limb16At env.toEnvironment out (x.eval env.toEnvironment).val) := by
  unfold unpack16
  apply completeJudge.bind (compactBits_complete env 254 (by decide) x hx)
  intro bits hmap
  exact completeJudge.pure _ (mkLimb16_at env.toEnvironment bits (x.eval env.toEnvironment) hx hmap)

def sqr16Ch0Z (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : ℤ :=
  a0 * (a0 + 2 ^ 17 * a1 + 2 ^ 33 * a2 + 2 ^ 49 * a3 + 2 ^ 65 * a4 + 2 ^ 81 * a5 + 2 ^ 97 * a6 + 2 ^ 113 * a7) + 2 ^ 32 * (a1 * (a1 + 2 ^ 17 * a2 + 2 ^ 33 * a3 + 2 ^ 49 * a4 + 2 ^ 65 * a5 + 2 ^ 81 * a6)) + 2 ^ 64 * (a2 * (a2 + 2 ^ 17 * a3 + 2 ^ 33 * a4 + 2 ^ 49 * a5)) + 2 ^ 96 * (a3 * (a3 + 2 ^ 17 * a4))

def sqr16Ch1Z (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) : ℤ :=
  a0 * (2 * a8 + 2 ^ 17 * a9 + 2 ^ 33 * a10 + 2 ^ 49 * a11 + 2 ^ 65 * a12 + 2 ^ 81 * a13 + 2 ^ 97 * a14 + 2 ^ 113 * a15) + a1 * (2 * a7 + 2 ^ 17 * a8 + 2 ^ 33 * a9 + 2 ^ 49 * a10 + 2 ^ 65 * a11 + 2 ^ 81 * a12 + 2 ^ 97 * a13 + 2 ^ 113 * a14) + a2 * (2 * a6 + 2 ^ 17 * a7 + 2 ^ 33 * a8 + 2 ^ 49 * a9 + 2 ^ 65 * a10 + 2 ^ 81 * a11 + 2 ^ 97 * a12 + 2 ^ 113 * a13) + a3 * (2 * a5 + 2 ^ 17 * a6 + 2 ^ 33 * a7 + 2 ^ 49 * a8 + 2 ^ 65 * a9 + 2 ^ 81 * a10 + 2 ^ 97 * a11 + 2 ^ 113 * a12) + a4 * (a4 + 2 ^ 17 * a5 + 2 ^ 33 * a6 + 2 ^ 49 * a7 + 2 ^ 65 * a8 + 2 ^ 81 * a9 + 2 ^ 97 * a10 + 2 ^ 113 * a11) + 2 ^ 32 * (a5 * (a5 + 2 ^ 17 * a6 + 2 ^ 33 * a7 + 2 ^ 49 * a8 + 2 ^ 65 * a9 + 2 ^ 81 * a10)) + 2 ^ 64 * (a6 * (a6 + 2 ^ 17 * a7 + 2 ^ 33 * a8 + 2 ^ 49 * a9)) + 2 ^ 96 * (a7 * (a7 + 2 ^ 17 * a8))

theorem sqr16_mod_B4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) :
    (2 ^ 256 : ℤ) ∣ (a0 + 2 ^ 16 * a1 + 2 ^ 32 * a2 + 2 ^ 48 * a3 + 2 ^ 64 * a4 + 2 ^ 80 * a5 + 2 ^ 96 * a6 + 2 ^ 112 * a7 + 2 ^ 128 * a8 + 2 ^ 144 * a9 + 2 ^ 160 * a10 + 2 ^ 176 * a11 + 2 ^ 192 * a12 + 2 ^ 208 * a13 + 2 ^ 224 * a14 + 2 ^ 240 * a15) * (a0 + 2 ^ 16 * a1 + 2 ^ 32 * a2 + 2 ^ 48 * a3 + 2 ^ 64 * a4 + 2 ^ 80 * a5 + 2 ^ 96 * a6 + 2 ^ 112 * a7 + 2 ^ 128 * a8 + 2 ^ 144 * a9 + 2 ^ 160 * a10 + 2 ^ 176 * a11 + 2 ^ 192 * a12 + 2 ^ 208 * a13 + 2 ^ 224 * a14 + 2 ^ 240 * a15) -
      (sqr16Ch0Z a0 a1 a2 a3 a4 a5 a6 a7 + 2 ^ 128 * sqr16Ch1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) := by
  unfold sqr16Ch0Z sqr16Ch1Z
  refine ⟨a1 * a15 + a2 * a14 + 2 ^ 16 * (a2 * a15) + a3 * a13 + 2 ^ 16 * (a3 * a14) + 2 ^ 32 * (a3 * a15) + a4 * a12 + 2 ^ 16 * (a4 * a13) + 2 ^ 32 * (a4 * a14) + 2 ^ 48 * (a4 * a15) + a5 * a11 + 2 ^ 16 * (a5 * a12) + 2 ^ 32 * (a5 * a13) + 2 ^ 48 * (a5 * a14) + 2 ^ 64 * (a5 * a15) + a6 * a10 + 2 ^ 16 * (a6 * a11) + 2 ^ 32 * (a6 * a12) + 2 ^ 48 * (a6 * a13) + 2 ^ 64 * (a6 * a14) + 2 ^ 80 * (a6 * a15) + a7 * a9 + 2 ^ 16 * (a7 * a10) + 2 ^ 32 * (a7 * a11) + 2 ^ 48 * (a7 * a12) + 2 ^ 64 * (a7 * a13) + 2 ^ 80 * (a7 * a14) + 2 ^ 96 * (a7 * a15) + a8 * a8 + 2 ^ 16 * (a8 * a9) + 2 ^ 32 * (a8 * a10) + 2 ^ 48 * (a8 * a11) + 2 ^ 64 * (a8 * a12) + 2 ^ 80 * (a8 * a13) + 2 ^ 96 * (a8 * a14) + 2 ^ 112 * (a8 * a15) + a9 * a7 + 2 ^ 16 * (a9 * a8) + 2 ^ 32 * (a9 * a9) + 2 ^ 48 * (a9 * a10) + 2 ^ 64 * (a9 * a11) + 2 ^ 80 * (a9 * a12) + 2 ^ 96 * (a9 * a13) + 2 ^ 112 * (a9 * a14) + 2 ^ 128 * (a9 * a15) + a10 * a6 + 2 ^ 16 * (a10 * a7) + 2 ^ 32 * (a10 * a8) + 2 ^ 48 * (a10 * a9) + 2 ^ 64 * (a10 * a10) + 2 ^ 80 * (a10 * a11) + 2 ^ 96 * (a10 * a12) + 2 ^ 112 * (a10 * a13) + 2 ^ 128 * (a10 * a14) + 2 ^ 144 * (a10 * a15) + a11 * a5 + 2 ^ 16 * (a11 * a6) + 2 ^ 32 * (a11 * a7) + 2 ^ 48 * (a11 * a8) + 2 ^ 64 * (a11 * a9) + 2 ^ 80 * (a11 * a10) + 2 ^ 96 * (a11 * a11) + 2 ^ 112 * (a11 * a12) + 2 ^ 128 * (a11 * a13) + 2 ^ 144 * (a11 * a14) + 2 ^ 160 * (a11 * a15) + a12 * a4 + 2 ^ 16 * (a12 * a5) + 2 ^ 32 * (a12 * a6) + 2 ^ 48 * (a12 * a7) + 2 ^ 64 * (a12 * a8) + 2 ^ 80 * (a12 * a9) + 2 ^ 96 * (a12 * a10) + 2 ^ 112 * (a12 * a11) + 2 ^ 128 * (a12 * a12) + 2 ^ 144 * (a12 * a13) + 2 ^ 160 * (a12 * a14) + 2 ^ 176 * (a12 * a15) + a13 * a3 + 2 ^ 16 * (a13 * a4) + 2 ^ 32 * (a13 * a5) + 2 ^ 48 * (a13 * a6) + 2 ^ 64 * (a13 * a7) + 2 ^ 80 * (a13 * a8) + 2 ^ 96 * (a13 * a9) + 2 ^ 112 * (a13 * a10) + 2 ^ 128 * (a13 * a11) + 2 ^ 144 * (a13 * a12) + 2 ^ 160 * (a13 * a13) + 2 ^ 176 * (a13 * a14) + 2 ^ 192 * (a13 * a15) + a14 * a2 + 2 ^ 16 * (a14 * a3) + 2 ^ 32 * (a14 * a4) + 2 ^ 48 * (a14 * a5) + 2 ^ 64 * (a14 * a6) + 2 ^ 80 * (a14 * a7) + 2 ^ 96 * (a14 * a8) + 2 ^ 112 * (a14 * a9) + 2 ^ 128 * (a14 * a10) + 2 ^ 144 * (a14 * a11) + 2 ^ 160 * (a14 * a12) + 2 ^ 176 * (a14 * a13) + 2 ^ 192 * (a14 * a14) + 2 ^ 208 * (a14 * a15) + a15 * a1 + 2 ^ 16 * (a15 * a2) + 2 ^ 32 * (a15 * a3) + 2 ^ 48 * (a15 * a4) + 2 ^ 64 * (a15 * a5) + 2 ^ 80 * (a15 * a6) + 2 ^ 96 * (a15 * a7) + 2 ^ 112 * (a15 * a8) + 2 ^ 128 * (a15 * a9) + 2 ^ 144 * (a15 * a10) + 2 ^ 160 * (a15 * a11) + 2 ^ 176 * (a15 * a12) + 2 ^ 192 * (a15 * a13) + 2 ^ 208 * (a15 * a14) + 2 ^ 224 * (a15 * a15), by ring⟩

def sqr16Limbs (a : Limb16) : Circuit Host (Wire × Wire) := do
  let p0 ← mulWire16 a.l0 (a.l0 + constWire (2 ^ 17) * a.l1 + constWire (2 ^ 33) * a.l2 + constWire (2 ^ 49) * a.l3 + constWire (2 ^ 65) * a.l4 + constWire (2 ^ 81) * a.l5 + constWire (2 ^ 97) * a.l6 + constWire (2 ^ 113) * a.l7)
  let p1 ← mulWire16 a.l1 (a.l1 + constWire (2 ^ 17) * a.l2 + constWire (2 ^ 33) * a.l3 + constWire (2 ^ 49) * a.l4 + constWire (2 ^ 65) * a.l5 + constWire (2 ^ 81) * a.l6)
  let p2 ← mulWire16 a.l2 (a.l2 + constWire (2 ^ 17) * a.l3 + constWire (2 ^ 33) * a.l4 + constWire (2 ^ 49) * a.l5)
  let p3 ← mulWire16 a.l3 (a.l3 + constWire (2 ^ 17) * a.l4)
  let q0 ← mulWire16 a.l0 (constWire (2) * a.l8 + constWire (2 ^ 17) * a.l9 + constWire (2 ^ 33) * a.l10 + constWire (2 ^ 49) * a.l11 + constWire (2 ^ 65) * a.l12 + constWire (2 ^ 81) * a.l13 + constWire (2 ^ 97) * a.l14 + constWire (2 ^ 113) * a.l15)
  let q1 ← mulWire16 a.l1 (constWire (2) * a.l7 + constWire (2 ^ 17) * a.l8 + constWire (2 ^ 33) * a.l9 + constWire (2 ^ 49) * a.l10 + constWire (2 ^ 65) * a.l11 + constWire (2 ^ 81) * a.l12 + constWire (2 ^ 97) * a.l13 + constWire (2 ^ 113) * a.l14)
  let q2 ← mulWire16 a.l2 (constWire (2) * a.l6 + constWire (2 ^ 17) * a.l7 + constWire (2 ^ 33) * a.l8 + constWire (2 ^ 49) * a.l9 + constWire (2 ^ 65) * a.l10 + constWire (2 ^ 81) * a.l11 + constWire (2 ^ 97) * a.l12 + constWire (2 ^ 113) * a.l13)
  let q3 ← mulWire16 a.l3 (constWire (2) * a.l5 + constWire (2 ^ 17) * a.l6 + constWire (2 ^ 33) * a.l7 + constWire (2 ^ 49) * a.l8 + constWire (2 ^ 65) * a.l9 + constWire (2 ^ 81) * a.l10 + constWire (2 ^ 97) * a.l11 + constWire (2 ^ 113) * a.l12)
  let q4 ← mulWire16 a.l4 (a.l4 + constWire (2 ^ 17) * a.l5 + constWire (2 ^ 33) * a.l6 + constWire (2 ^ 49) * a.l7 + constWire (2 ^ 65) * a.l8 + constWire (2 ^ 81) * a.l9 + constWire (2 ^ 97) * a.l10 + constWire (2 ^ 113) * a.l11)
  let q5 ← mulWire16 a.l5 (a.l5 + constWire (2 ^ 17) * a.l6 + constWire (2 ^ 33) * a.l7 + constWire (2 ^ 49) * a.l8 + constWire (2 ^ 65) * a.l9 + constWire (2 ^ 81) * a.l10)
  let q6 ← mulWire16 a.l6 (a.l6 + constWire (2 ^ 17) * a.l7 + constWire (2 ^ 33) * a.l8 + constWire (2 ^ 49) * a.l9)
  let q7 ← mulWire16 a.l7 (a.l7 + constWire (2 ^ 17) * a.l8)
  let ch0 := p0 + constWire (2 ^ 32) * p1 + constWire (2 ^ 64) * p2 + constWire (2 ^ 96) * p3
  let ch1 := q0 + q1 + q2 + q3 + q4 + constWire (2 ^ 32) * q5 + constWire (2 ^ 64) * q6 + constWire (2 ^ 96) * q7
  return (ch0, ch1)

instance sqr16LimbsCost (a : Limb16) : Cost.HasCost (sqr16Limbs a) ⟨12, 12⟩ := by
  unfold sqr16Limbs; infer_instance

instance sqr16LimbsMeta (a : Limb16) : Metadata.Facts (sqr16Limbs a) := by
  unfold sqr16Limbs
  repeat (first | refine Metadata.bindMetadata (hc := mulWire16Meta _ _) (hf := fun _ => ?_) | exact inferInstance)

theorem sqr16Limbs_checked {aff : Prop} (a : Limb16) (ha : aff → Limb16Affine a) :
    Shape.Checked aff (sqr16Limbs a) H2Affine := by
  unfold sqr16Limbs
  apply Shape.Checked.bind (mulWire16_checked a.l0 _ (fun h => (ha h).1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).1 | exact (ha h).2.1 | exact (ha h).2.2.1 | exact (ha h).2.2.2.1 | exact (ha h).2.2.2.2.1 | exact (ha h).2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.1)))
  intro p0 hp0
  apply Shape.Checked.bind (mulWire16_checked a.l1 _ (fun h => (ha h).2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.1 | exact (ha h).2.2.1 | exact (ha h).2.2.2.1 | exact (ha h).2.2.2.2.1 | exact (ha h).2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.1)))
  intro p1 hp1
  apply Shape.Checked.bind (mulWire16_checked a.l2 _ (fun h => (ha h).2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.1 | exact (ha h).2.2.2.1 | exact (ha h).2.2.2.2.1 | exact (ha h).2.2.2.2.2.1)))
  intro p2 hp2
  apply Shape.Checked.bind (mulWire16_checked a.l3 _ (fun h => (ha h).2.2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.1 | exact (ha h).2.2.2.2.1)))
  intro p3 hp3
  apply Shape.Checked.bind (mulWire16_checked a.l0 _ (fun h => (ha h).1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))
  intro q0 hq0
  apply Shape.Checked.bind (mulWire16_checked a.l1 _ (fun h => (ha h).2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
  intro q1 hq1
  apply Shape.Checked.bind (mulWire16_checked a.l2 _ (fun h => (ha h).2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.2.1)))
  intro q2 hq2
  apply Shape.Checked.bind (mulWire16_checked a.l3 _ (fun h => (ha h).2.2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.2.1)))
  intro q3 hq3
  apply Shape.Checked.bind (mulWire16_checked a.l4 _ (fun h => (ha h).2.2.2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.1 | exact (ha h).2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.2.1)))
  intro q4 hq4
  apply Shape.Checked.bind (mulWire16_checked a.l5 _ (fun h => (ha h).2.2.2.2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.2.1)))
  intro q5 hq5
  apply Shape.Checked.bind (mulWire16_checked a.l6 _ (fun h => (ha h).2.2.2.2.2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.2.1)))
  intro q6 hq6
  apply Shape.Checked.bind (mulWire16_checked a.l7 _ (fun h => (ha h).2.2.2.2.2.2.2.1) (fun h => by
    repeat (first | apply Affine.add | apply Affine.fconst_mul | exact (ha h).2.2.2.2.2.2.2.1 | exact (ha h).2.2.2.2.2.2.2.2.1)))
  intro q7 hq7
  exact Shape.Checked.pure _ fun h =>
    ⟨by repeat (first | apply Affine.add | apply Affine.fconst_mul | exact hp0 h | exact hp1 h | exact hp2 h | exact hp3 h),
     by repeat (first | apply Affine.add | apply Affine.fconst_mul | exact hq0 h | exact hq1 h | exact hq2 h | exact hq3 h | exact hq4 h | exact hq5 h | exact hq6 h | exact hq7 h)⟩

theorem sqr16Limbs_safe {n : Nat} {a : Limb16} (ha : Limb16Reads n a) :
    Access.Safe n (sqr16Limbs a) H2Reads := by
  unfold sqr16Limbs
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.1 (by omega) | exact Access.readsLater ha.2.1 (by omega) | exact Access.readsLater ha.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega))))
  intro kp0 hkp0 p0 hp0
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.1 (by omega) | exact Access.readsLater ha.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega))))
  intro kp1 hkp1 p1 hp1
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.1 (by omega))))
  intro kp2 hkp2 p2 hp2
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.1 (by omega))))
  intro kp3 hkp3 p3 hp3
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega))))
  intro kq0 hkq0 q0 hq0
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq1 hkq1 q1 hq1
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq2 hkq2 q2 hq2
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq3 hkq3 q3 hq3
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq4 hkq4 q4 hq4
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.2.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq5 hkq5 q5 hq5
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.2.2.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq6 hkq6 q6 hq6
  apply Access.Safe.bind (mulWire16_safe (Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega)) (by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater ha.2.2.2.2.2.2.2.1 (by omega) | exact Access.readsLater ha.2.2.2.2.2.2.2.2.1 (by omega))))
  intro kq7 hkq7 q7 hq7
  exact Access.Safe.pure _ fun k hk =>
    ⟨by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater hp0 (by omega) | exact Access.readsLater hp1 (by omega) | exact Access.readsLater hp2 (by omega) | exact Access.readsLater hp3 (by omega)),
     by repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact Access.readsLater hq0 (by omega) | exact Access.readsLater hq1 (by omega) | exact Access.readsLater hq2 (by omega) | exact Access.readsLater hq3 (by omega) | exact Access.readsLater hq4 (by omega) | exact Access.readsLater hq5 (by omega) | exact Access.readsLater hq6 (by omega) | exact Access.readsLater hq7 (by omega))⟩

theorem sqr16Limbs_sound (env : Environment Host) (a : Limb16) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ)
    (ha0 : a.l0.eval env = (a0 : Host))
    (ha1 : a.l1.eval env = (a1 : Host))
    (ha2 : a.l2.eval env = (a2 : Host))
    (ha3 : a.l3.eval env = (a3 : Host))
    (ha4 : a.l4.eval env = (a4 : Host))
    (ha5 : a.l5.eval env = (a5 : Host))
    (ha6 : a.l6.eval env = (a6 : Host))
    (ha7 : a.l7.eval env = (a7 : Host))
    (ha8 : a.l8.eval env = (a8 : Host))
    (ha9 : a.l9.eval env = (a9 : Host))
    (ha10 : a.l10.eval env = (a10 : Host))
    (ha11 : a.l11.eval env = (a11 : Host))
    (ha12 : a.l12.eval env = (a12 : Host))
    (ha13 : a.l13.eval env = (a13 : Host))
    (ha14 : a.l14.eval env = (a14 : Host))
    (ha15 : a.l15.eval env = (a15 : Host))
    : soundJudge env (sqr16Limbs a) (fun ch =>
      ch.1.eval env = (sqr16Ch0Z a0 a1 a2 a3 a4 a5 a6 a7 : Host) ∧
      ch.2.eval env = (sqr16Ch1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Host)) := by
  unfold sqr16Limbs
  apply soundJudge.bind (mulWire16_sound env a.l0 _); intro p0 hp0
  apply soundJudge.bind (mulWire16_sound env a.l1 _); intro p1 hp1
  apply soundJudge.bind (mulWire16_sound env a.l2 _); intro p2 hp2
  apply soundJudge.bind (mulWire16_sound env a.l3 _); intro p3 hp3
  apply soundJudge.bind (mulWire16_sound env a.l0 _); intro q0 hq0
  apply soundJudge.bind (mulWire16_sound env a.l1 _); intro q1 hq1
  apply soundJudge.bind (mulWire16_sound env a.l2 _); intro q2 hq2
  apply soundJudge.bind (mulWire16_sound env a.l3 _); intro q3 hq3
  apply soundJudge.bind (mulWire16_sound env a.l4 _); intro q4 hq4
  apply soundJudge.bind (mulWire16_sound env a.l5 _); intro q5 hq5
  apply soundJudge.bind (mulWire16_sound env a.l6 _); intro q6 hq6
  apply soundJudge.bind (mulWire16_sound env a.l7 _); intro q7 hq7
  apply soundJudge.pure; refine ⟨?_, ?_⟩
  · unfold sqr16Ch0Z; simp only [Expression.eval, constWire, hp0, hp1, hp2, hp3, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; push_cast; ring
  · unfold sqr16Ch1Z; simp only [Expression.eval, constWire, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15]; push_cast; ring

theorem sqr16Limbs_complete (env : ProverEnvironment Host) (a : Limb16) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ)
    (ha0 : a.l0.eval env.toEnvironment = (a0 : Host))
    (ha1 : a.l1.eval env.toEnvironment = (a1 : Host))
    (ha2 : a.l2.eval env.toEnvironment = (a2 : Host))
    (ha3 : a.l3.eval env.toEnvironment = (a3 : Host))
    (ha4 : a.l4.eval env.toEnvironment = (a4 : Host))
    (ha5 : a.l5.eval env.toEnvironment = (a5 : Host))
    (ha6 : a.l6.eval env.toEnvironment = (a6 : Host))
    (ha7 : a.l7.eval env.toEnvironment = (a7 : Host))
    (ha8 : a.l8.eval env.toEnvironment = (a8 : Host))
    (ha9 : a.l9.eval env.toEnvironment = (a9 : Host))
    (ha10 : a.l10.eval env.toEnvironment = (a10 : Host))
    (ha11 : a.l11.eval env.toEnvironment = (a11 : Host))
    (ha12 : a.l12.eval env.toEnvironment = (a12 : Host))
    (ha13 : a.l13.eval env.toEnvironment = (a13 : Host))
    (ha14 : a.l14.eval env.toEnvironment = (a14 : Host))
    (ha15 : a.l15.eval env.toEnvironment = (a15 : Host))
    : completeJudge env (sqr16Limbs a) (fun ch =>
      ch.1.eval env.toEnvironment = (sqr16Ch0Z a0 a1 a2 a3 a4 a5 a6 a7 : Host) ∧
      ch.2.eval env.toEnvironment = (sqr16Ch1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Host)) := by
  unfold sqr16Limbs
  apply completeJudge.bind (mulWire16_complete env a.l0 _); intro p0 hp0
  apply completeJudge.bind (mulWire16_complete env a.l1 _); intro p1 hp1
  apply completeJudge.bind (mulWire16_complete env a.l2 _); intro p2 hp2
  apply completeJudge.bind (mulWire16_complete env a.l3 _); intro p3 hp3
  apply completeJudge.bind (mulWire16_complete env a.l0 _); intro q0 hq0
  apply completeJudge.bind (mulWire16_complete env a.l1 _); intro q1 hq1
  apply completeJudge.bind (mulWire16_complete env a.l2 _); intro q2 hq2
  apply completeJudge.bind (mulWire16_complete env a.l3 _); intro q3 hq3
  apply completeJudge.bind (mulWire16_complete env a.l4 _); intro q4 hq4
  apply completeJudge.bind (mulWire16_complete env a.l5 _); intro q5 hq5
  apply completeJudge.bind (mulWire16_complete env a.l6 _); intro q6 hq6
  apply completeJudge.bind (mulWire16_complete env a.l7 _); intro q7 hq7
  apply completeJudge.pure; refine ⟨?_, ?_⟩
  · unfold sqr16Ch0Z; simp only [Expression.eval, constWire, hp0, hp1, hp2, hp3, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; push_cast; ring
  · unfold sqr16Ch1Z; simp only [Expression.eval, constWire, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15]; push_cast; ring

def mul16QCh0Z (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : ℤ :=
  a0 * (53438638232309528389504892708671455233 : ℤ) + a1 * (308757209259525033004563475165826056192 : ℤ) + a2 * (161799445547771600964252144911492579328 : ℤ) + a3 * (149627795396180811012426738248441659392 : ℤ) + a4 * (90231523421928886332655488608040386560 : ℤ) + a5 * (326428994383815093849548074698563125248 : ℤ) + a6 * (319014719067607972011178032060826648576 : ℤ) + a7 * (5192296858534827628530496329220096 : ℤ)

def mul16QCh1Z (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) : ℤ :=
  a0 * (64323764613183177041862057485226039389 : ℤ) + a1 * (104276272987005231187162487029113890867 : ℤ) + a2 * (299333970088607810391883495238729459784 : ℤ) + a3 * (212893101819981642394000131368254208441 : ℤ) + a4 * (244994748918975471370330039979366510737 : ℤ) + a5 * (92664356416031670082023027212358337505 : ℤ) + a6 * (172142009983711528077867161780505146771 : ℤ) + a7 * (117455762645824909843954261773784444928 : ℤ) + a8 * (53438638232309528389504892708671455233 : ℤ) + a9 * (308757209259525033004563475165826056192 : ℤ) + a10 * (161799445547771600964252144911492579328 : ℤ) + a11 * (149627795396180811012426738248441659392 : ℤ) + a12 * (90231523421928886332655488608040386560 : ℤ) + a13 * (326428994383815093849548074698563125248 : ℤ) + a14 * (319014719067607972011178032060826648576 : ℤ) + a15 * (5192296858534827628530496329220096 : ℤ)

theorem mul16_q_mod_B4 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ) :
    (2 ^ 256 : ℤ) ∣ (a0 + 2 ^ 16 * a1 + 2 ^ 32 * a2 + 2 ^ 48 * a3 + 2 ^ 64 * a4 + 2 ^ 80 * a5 + 2 ^ 96 * a6 + 2 ^ 112 * a7 + 2 ^ 128 * a8 + 2 ^ 144 * a9 + 2 ^ 160 * a10 + 2 ^ 176 * a11 + 2 ^ 192 * a12 + 2 ^ 208 * a13 + 2 ^ 224 * a14 + 2 ^ 240 * a15) * (q : ℤ) -
      (mul16QCh0Z a0 a1 a2 a3 a4 a5 a6 a7 + 2 ^ 128 * mul16QCh1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) := by
  have hq : (q : ℤ) = (1 : ℤ) + 2 ^ 16 * (61440 : ℤ) + 2 ^ 32 * (62867 : ℤ) + 2 ^ 48 * (17377 : ℤ) + 2 ^ 64 * (28817 : ℤ) + 2 ^ 80 * (31161 : ℤ) + 2 ^ 96 * (59464 : ℤ) + 2 ^ 112 * (10291 : ℤ) + 2 ^ 128 * (22621 : ℤ) + 2 ^ 144 * (33153 : ℤ) + 2 ^ 160 * (17846 : ℤ) + 2 ^ 176 * (47184 : ℤ) + 2 ^ 192 * (41001 : ℤ) + 2 ^ 208 * (57649 : ℤ) + 2 ^ 224 * (20082 : ℤ) + 2 ^ 240 * (12388 : ℤ) := by decide
  rw [hq]
  unfold mul16QCh0Z mul16QCh1Z
  refine ⟨a1 * (12388 : ℤ) + a2 * (20082 : ℤ) + 2 ^ 16 * (a2 * (12388 : ℤ)) + a3 * (57649 : ℤ) + 2 ^ 16 * (a3 * (20082 : ℤ)) + 2 ^ 32 * (a3 * (12388 : ℤ)) + a4 * (41001 : ℤ) + 2 ^ 16 * (a4 * (57649 : ℤ)) + 2 ^ 32 * (a4 * (20082 : ℤ)) + 2 ^ 48 * (a4 * (12388 : ℤ)) + a5 * (47184 : ℤ) + 2 ^ 16 * (a5 * (41001 : ℤ)) + 2 ^ 32 * (a5 * (57649 : ℤ)) + 2 ^ 48 * (a5 * (20082 : ℤ)) + 2 ^ 64 * (a5 * (12388 : ℤ)) + a6 * (17846 : ℤ) + 2 ^ 16 * (a6 * (47184 : ℤ)) + 2 ^ 32 * (a6 * (41001 : ℤ)) + 2 ^ 48 * (a6 * (57649 : ℤ)) + 2 ^ 64 * (a6 * (20082 : ℤ)) + 2 ^ 80 * (a6 * (12388 : ℤ)) + a7 * (33153 : ℤ) + 2 ^ 16 * (a7 * (17846 : ℤ)) + 2 ^ 32 * (a7 * (47184 : ℤ)) + 2 ^ 48 * (a7 * (41001 : ℤ)) + 2 ^ 64 * (a7 * (57649 : ℤ)) + 2 ^ 80 * (a7 * (20082 : ℤ)) + 2 ^ 96 * (a7 * (12388 : ℤ)) + a8 * (22621 : ℤ) + 2 ^ 16 * (a8 * (33153 : ℤ)) + 2 ^ 32 * (a8 * (17846 : ℤ)) + 2 ^ 48 * (a8 * (47184 : ℤ)) + 2 ^ 64 * (a8 * (41001 : ℤ)) + 2 ^ 80 * (a8 * (57649 : ℤ)) + 2 ^ 96 * (a8 * (20082 : ℤ)) + 2 ^ 112 * (a8 * (12388 : ℤ)) + a9 * (10291 : ℤ) + 2 ^ 16 * (a9 * (22621 : ℤ)) + 2 ^ 32 * (a9 * (33153 : ℤ)) + 2 ^ 48 * (a9 * (17846 : ℤ)) + 2 ^ 64 * (a9 * (47184 : ℤ)) + 2 ^ 80 * (a9 * (41001 : ℤ)) + 2 ^ 96 * (a9 * (57649 : ℤ)) + 2 ^ 112 * (a9 * (20082 : ℤ)) + 2 ^ 128 * (a9 * (12388 : ℤ)) + a10 * (59464 : ℤ) + 2 ^ 16 * (a10 * (10291 : ℤ)) + 2 ^ 32 * (a10 * (22621 : ℤ)) + 2 ^ 48 * (a10 * (33153 : ℤ)) + 2 ^ 64 * (a10 * (17846 : ℤ)) + 2 ^ 80 * (a10 * (47184 : ℤ)) + 2 ^ 96 * (a10 * (41001 : ℤ)) + 2 ^ 112 * (a10 * (57649 : ℤ)) + 2 ^ 128 * (a10 * (20082 : ℤ)) + 2 ^ 144 * (a10 * (12388 : ℤ)) + a11 * (31161 : ℤ) + 2 ^ 16 * (a11 * (59464 : ℤ)) + 2 ^ 32 * (a11 * (10291 : ℤ)) + 2 ^ 48 * (a11 * (22621 : ℤ)) + 2 ^ 64 * (a11 * (33153 : ℤ)) + 2 ^ 80 * (a11 * (17846 : ℤ)) + 2 ^ 96 * (a11 * (47184 : ℤ)) + 2 ^ 112 * (a11 * (41001 : ℤ)) + 2 ^ 128 * (a11 * (57649 : ℤ)) + 2 ^ 144 * (a11 * (20082 : ℤ)) + 2 ^ 160 * (a11 * (12388 : ℤ)) + a12 * (28817 : ℤ) + 2 ^ 16 * (a12 * (31161 : ℤ)) + 2 ^ 32 * (a12 * (59464 : ℤ)) + 2 ^ 48 * (a12 * (10291 : ℤ)) + 2 ^ 64 * (a12 * (22621 : ℤ)) + 2 ^ 80 * (a12 * (33153 : ℤ)) + 2 ^ 96 * (a12 * (17846 : ℤ)) + 2 ^ 112 * (a12 * (47184 : ℤ)) + 2 ^ 128 * (a12 * (41001 : ℤ)) + 2 ^ 144 * (a12 * (57649 : ℤ)) + 2 ^ 160 * (a12 * (20082 : ℤ)) + 2 ^ 176 * (a12 * (12388 : ℤ)) + a13 * (17377 : ℤ) + 2 ^ 16 * (a13 * (28817 : ℤ)) + 2 ^ 32 * (a13 * (31161 : ℤ)) + 2 ^ 48 * (a13 * (59464 : ℤ)) + 2 ^ 64 * (a13 * (10291 : ℤ)) + 2 ^ 80 * (a13 * (22621 : ℤ)) + 2 ^ 96 * (a13 * (33153 : ℤ)) + 2 ^ 112 * (a13 * (17846 : ℤ)) + 2 ^ 128 * (a13 * (47184 : ℤ)) + 2 ^ 144 * (a13 * (41001 : ℤ)) + 2 ^ 160 * (a13 * (57649 : ℤ)) + 2 ^ 176 * (a13 * (20082 : ℤ)) + 2 ^ 192 * (a13 * (12388 : ℤ)) + a14 * (62867 : ℤ) + 2 ^ 16 * (a14 * (17377 : ℤ)) + 2 ^ 32 * (a14 * (28817 : ℤ)) + 2 ^ 48 * (a14 * (31161 : ℤ)) + 2 ^ 64 * (a14 * (59464 : ℤ)) + 2 ^ 80 * (a14 * (10291 : ℤ)) + 2 ^ 96 * (a14 * (22621 : ℤ)) + 2 ^ 112 * (a14 * (33153 : ℤ)) + 2 ^ 128 * (a14 * (17846 : ℤ)) + 2 ^ 144 * (a14 * (47184 : ℤ)) + 2 ^ 160 * (a14 * (41001 : ℤ)) + 2 ^ 176 * (a14 * (57649 : ℤ)) + 2 ^ 192 * (a14 * (20082 : ℤ)) + 2 ^ 208 * (a14 * (12388 : ℤ)) + a15 * (61440 : ℤ) + 2 ^ 16 * (a15 * (62867 : ℤ)) + 2 ^ 32 * (a15 * (17377 : ℤ)) + 2 ^ 48 * (a15 * (28817 : ℤ)) + 2 ^ 64 * (a15 * (31161 : ℤ)) + 2 ^ 80 * (a15 * (59464 : ℤ)) + 2 ^ 96 * (a15 * (10291 : ℤ)) + 2 ^ 112 * (a15 * (22621 : ℤ)) + 2 ^ 128 * (a15 * (33153 : ℤ)) + 2 ^ 144 * (a15 * (17846 : ℤ)) + 2 ^ 160 * (a15 * (47184 : ℤ)) + 2 ^ 176 * (a15 * (41001 : ℤ)) + 2 ^ 192 * (a15 * (57649 : ℤ)) + 2 ^ 208 * (a15 * (20082 : ℤ)) + 2 ^ 224 * (a15 * (12388 : ℤ)), by ring⟩

def constMul16QCh0 (x : Limb16) : Wire :=
  constWire (53438638232309528389504892708671455233) * x.l0 + constWire (308757209259525033004563475165826056192) * x.l1 + constWire (161799445547771600964252144911492579328) * x.l2 + constWire (149627795396180811012426738248441659392) * x.l3 + constWire (90231523421928886332655488608040386560) * x.l4 + constWire (326428994383815093849548074698563125248) * x.l5 + constWire (319014719067607972011178032060826648576) * x.l6 + constWire (5192296858534827628530496329220096) * x.l7

def constMul16QCh1 (x : Limb16) : Wire :=
  constWire (64323764613183177041862057485226039389) * x.l0 + constWire (104276272987005231187162487029113890867) * x.l1 + constWire (299333970088607810391883495238729459784) * x.l2 + constWire (212893101819981642394000131368254208441) * x.l3 + constWire (244994748918975471370330039979366510737) * x.l4 + constWire (92664356416031670082023027212358337505) * x.l5 + constWire (172142009983711528077867161780505146771) * x.l6 + constWire (117455762645824909843954261773784444928) * x.l7 + constWire (53438638232309528389504892708671455233) * x.l8 + constWire (308757209259525033004563475165826056192) * x.l9 + constWire (161799445547771600964252144911492579328) * x.l10 + constWire (149627795396180811012426738248441659392) * x.l11 + constWire (90231523421928886332655488608040386560) * x.l12 + constWire (326428994383815093849548074698563125248) * x.l13 + constWire (319014719067607972011178032060826648576) * x.l14 + constWire (5192296858534827628530496329220096) * x.l15

theorem constMul16QCh0_affine {x : Limb16} (hx : Limb16Affine x) : Affine (constMul16QCh0 x) := by
  unfold constMul16QCh0
  repeat (first | apply Affine.add | apply Affine.fconst_mul | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2.1 | exact hx.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.1)

theorem constMul16QCh1_affine {x : Limb16} (hx : Limb16Affine x) : Affine (constMul16QCh1 x) := by
  unfold constMul16QCh1
  repeat (first | apply Affine.add | apply Affine.fconst_mul | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2.1 | exact hx.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem constMul16QCh0_reads {n : ℕ} {x : Limb16} (hx : Limb16Reads n x) : Access.Reads n (constMul16QCh0 x) := by
  unfold constMul16QCh0
  repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2.1 | exact hx.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.1)

theorem constMul16QCh1_reads {n : ℕ} {x : Limb16} (hx : Limb16Reads n x) : Access.Reads n (constMul16QCh1 x) := by
  unfold constMul16QCh1
  repeat (first | apply Access.plus | apply Access.times | apply Access.constReads | exact hx.1 | exact hx.2.1 | exact hx.2.2.1 | exact hx.2.2.2.1 | exact hx.2.2.2.2.1 | exact hx.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 | exact hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem constMul16QCh0_eval (env : Environment Host) (x : Limb16) (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ)
    (ha0 : x.l0.eval env = (a0 : Host))
    (ha1 : x.l1.eval env = (a1 : Host))
    (ha2 : x.l2.eval env = (a2 : Host))
    (ha3 : x.l3.eval env = (a3 : Host))
    (ha4 : x.l4.eval env = (a4 : Host))
    (ha5 : x.l5.eval env = (a5 : Host))
    (ha6 : x.l6.eval env = (a6 : Host))
    (ha7 : x.l7.eval env = (a7 : Host))
    : (constMul16QCh0 x).eval env = (mul16QCh0Z a0 a1 a2 a3 a4 a5 a6 a7 : Host) := by
  unfold constMul16QCh0 mul16QCh0Z constWire
  simp only [Expression.eval, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7]; push_cast; ring

theorem constMul16QCh1_eval (env : Environment Host) (x : Limb16) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ)
    (ha0 : x.l0.eval env = (a0 : Host))
    (ha1 : x.l1.eval env = (a1 : Host))
    (ha2 : x.l2.eval env = (a2 : Host))
    (ha3 : x.l3.eval env = (a3 : Host))
    (ha4 : x.l4.eval env = (a4 : Host))
    (ha5 : x.l5.eval env = (a5 : Host))
    (ha6 : x.l6.eval env = (a6 : Host))
    (ha7 : x.l7.eval env = (a7 : Host))
    (ha8 : x.l8.eval env = (a8 : Host))
    (ha9 : x.l9.eval env = (a9 : Host))
    (ha10 : x.l10.eval env = (a10 : Host))
    (ha11 : x.l11.eval env = (a11 : Host))
    (ha12 : x.l12.eval env = (a12 : Host))
    (ha13 : x.l13.eval env = (a13 : Host))
    (ha14 : x.l14.eval env = (a14 : Host))
    (ha15 : x.l15.eval env = (a15 : Host))
    : (constMul16QCh1 x).eval env = (mul16QCh1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Host) := by
  unfold constMul16QCh1 mul16QCh1Z constWire
  simp only [Expression.eval, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15]; push_cast; ring

theorem sqr16Ch0_bounds (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ)
    (ha0n : 0 ≤ a0) (ha0 : a0 < 2 ^ 16)
    (ha1n : 0 ≤ a1) (ha1 : a1 < 2 ^ 16)
    (ha2n : 0 ≤ a2) (ha2 : a2 < 2 ^ 16)
    (ha3n : 0 ≤ a3) (ha3 : a3 < 2 ^ 16)
    (ha4n : 0 ≤ a4) (ha4 : a4 < 2 ^ 16)
    (ha5n : 0 ≤ a5) (ha5 : a5 < 2 ^ 16)
    (ha6n : 0 ≤ a6) (ha6 : a6 < 2 ^ 16)
    (ha7n : 0 ≤ a7) (ha7 : a7 < 2 ^ 16)
    : 0 ≤ sqr16Ch0Z a0 a1 a2 a3 a4 a5 a6 a7 ∧ sqr16Ch0Z a0 a1 a2 a3 a4 a5 a6 a7 < 524285 * 2 ^ 128 := by
  unfold sqr16Ch0Z
  refine ⟨by positivity, ?_⟩
  have hp0 : a0 * (a0 + 2 ^ 17 * a1 + 2 ^ 33 * a2 + 2 ^ 49 * a3 + 2 ^ 65 * a4 + 2 ^ 81 * a5 + 2 ^ 97 * a6 + 2 ^ 113 * a7) ≤ (2 ^ 16 - 1) * (2 ^ 129) :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hp1 : a1 * (a1 + 2 ^ 17 * a2 + 2 ^ 33 * a3 + 2 ^ 49 * a4 + 2 ^ 65 * a5 + 2 ^ 81 * a6) ≤ (2 ^ 16 - 1) * (2 ^ 97) :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hp2 : a2 * (a2 + 2 ^ 17 * a3 + 2 ^ 33 * a4 + 2 ^ 49 * a5) ≤ (2 ^ 16 - 1) * (2 ^ 65) :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hp3 : a3 * (a3 + 2 ^ 17 * a4) ≤ (2 ^ 16 - 1) * (2 ^ 33) :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hsum : (2 ^ 16 - 1 : ℤ) * 2 ^ 129 + 2 ^ 32 * ((2 ^ 16 - 1) * 2 ^ 97) + 2 ^ 64 * ((2 ^ 16 - 1) * 2 ^ 65) + 2 ^ 96 * ((2 ^ 16 - 1) * 2 ^ 33) < 524285 * 2 ^ 128 := by norm_num
  linarith [hp0, hp1, hp2, hp3, hsum]

theorem sqr16Ch1_bounds (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ)
    (ha0n : 0 ≤ a0) (ha0 : a0 < 2 ^ 16)
    (ha1n : 0 ≤ a1) (ha1 : a1 < 2 ^ 16)
    (ha2n : 0 ≤ a2) (ha2 : a2 < 2 ^ 16)
    (ha3n : 0 ≤ a3) (ha3 : a3 < 2 ^ 16)
    (ha4n : 0 ≤ a4) (ha4 : a4 < 2 ^ 16)
    (ha5n : 0 ≤ a5) (ha5 : a5 < 2 ^ 16)
    (ha6n : 0 ≤ a6) (ha6 : a6 < 2 ^ 16)
    (ha7n : 0 ≤ a7) (ha7 : a7 < 2 ^ 16)
    (ha8n : 0 ≤ a8) (ha8 : a8 < 2 ^ 16)
    (ha9n : 0 ≤ a9) (ha9 : a9 < 2 ^ 16)
    (ha10n : 0 ≤ a10) (ha10 : a10 < 2 ^ 16)
    (ha11n : 0 ≤ a11) (ha11 : a11 < 2 ^ 16)
    (ha12n : 0 ≤ a12) (ha12 : a12 < 2 ^ 16)
    (ha13n : 0 ≤ a13) (ha13 : a13 < 2 ^ 16)
    (ha14n : 0 ≤ a14) (ha14 : a14 < 2 ^ 16)
    (ha15n : 0 ≤ a15) (ha15 : a15 < 2 ^ 14)
    : 0 ≤ sqr16Ch1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧ sqr16Ch1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 < 951000 * 2 ^ 128 := by
  unfold sqr16Ch1Z
  refine ⟨by positivity, ?_⟩
  have hq0 : a0 * (2 * a8 + 2 ^ 17 * a9 + 2 ^ 33 * a10 + 2 ^ 49 * a11 + 2 ^ 65 * a12 + 2 ^ 81 * a13 + 2 ^ 97 * a14 + 2 ^ 113 * a15) ≤ 2 ^ 16 * (2 ^ 127 + 2 ^ 113) :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq1 : a1 * (2 * a7 + 2 ^ 17 * a8 + 2 ^ 33 * a9 + 2 ^ 49 * a10 + 2 ^ 65 * a11 + 2 ^ 81 * a12 + 2 ^ 97 * a13 + 2 ^ 113 * a14) ≤ 2 ^ 16 * 2 ^ 129 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq2 : a2 * (2 * a6 + 2 ^ 17 * a7 + 2 ^ 33 * a8 + 2 ^ 49 * a9 + 2 ^ 65 * a10 + 2 ^ 81 * a11 + 2 ^ 97 * a12 + 2 ^ 113 * a13) ≤ 2 ^ 16 * 2 ^ 129 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq3 : a3 * (2 * a5 + 2 ^ 17 * a6 + 2 ^ 33 * a7 + 2 ^ 49 * a8 + 2 ^ 65 * a9 + 2 ^ 81 * a10 + 2 ^ 97 * a11 + 2 ^ 113 * a12) ≤ 2 ^ 16 * 2 ^ 129 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq4 : a4 * (a4 + 2 ^ 17 * a5 + 2 ^ 33 * a6 + 2 ^ 49 * a7 + 2 ^ 65 * a8 + 2 ^ 81 * a9 + 2 ^ 97 * a10 + 2 ^ 113 * a11) ≤ 2 ^ 16 * 2 ^ 129 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq5 : a5 * (a5 + 2 ^ 17 * a6 + 2 ^ 33 * a7 + 2 ^ 49 * a8 + 2 ^ 65 * a9 + 2 ^ 81 * a10) ≤ 2 ^ 16 * 2 ^ 97 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq6 : a6 * (a6 + 2 ^ 17 * a7 + 2 ^ 33 * a8 + 2 ^ 49 * a9) ≤ 2 ^ 16 * 2 ^ 65 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hq7 : a7 * (a7 + 2 ^ 17 * a8) ≤ 2 ^ 16 * 2 ^ 33 :=
    Int.mul_le_mul (by omega) (by omega) (by positivity) (by norm_num)
  have hsum : (2 ^ 16 * (2 ^ 127 + 2 ^ 113) + 2 ^ 16 * 2 ^ 129 + 2 ^ 16 * 2 ^ 129 + 2 ^ 16 * 2 ^ 129 + 2 ^ 16 * 2 ^ 129 + 2 ^ 32 * (2 ^ 16 * 2 ^ 97) + 2 ^ 64 * (2 ^ 16 * 2 ^ 65) + 2 ^ 96 * (2 ^ 16 * 2 ^ 33) : ℤ) < 951000 * 2 ^ 128 := by norm_num
  linarith [hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hsum]

theorem mul16Ch0_q_bounds (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ)
    (ha0n : 0 ≤ a0) (ha0 : a0 < 2 ^ 16)
    (ha1n : 0 ≤ a1) (ha1 : a1 < 2 ^ 16)
    (ha2n : 0 ≤ a2) (ha2 : a2 < 2 ^ 16)
    (ha3n : 0 ≤ a3) (ha3 : a3 < 2 ^ 16)
    (ha4n : 0 ≤ a4) (ha4 : a4 < 2 ^ 16)
    (ha5n : 0 ≤ a5) (ha5 : a5 < 2 ^ 16)
    (ha6n : 0 ≤ a6) (ha6 : a6 < 2 ^ 16)
    (ha7n : 0 ≤ a7) (ha7 : a7 < 2 ^ 16)
    : 0 ≤ mul16QCh0Z a0 a1 a2 a3 a4 a5 a6 a7 ∧ mul16QCh0Z a0 a1 a2 a3 a4 a5 a6 a7 < 272000 * 2 ^ 128 := by
  unfold mul16QCh0Z
  refine ⟨by positivity, ?_⟩
  have ht0 : a0 * (53438638232309528389504892708671455233 : ℤ) ≤ (2 ^ 16 - 1) * 53438638232309528389504892708671455233 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht1 : a1 * (308757209259525033004563475165826056192 : ℤ) ≤ (2 ^ 16 - 1) * 308757209259525033004563475165826056192 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht2 : a2 * (161799445547771600964252144911492579328 : ℤ) ≤ (2 ^ 16 - 1) * 161799445547771600964252144911492579328 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht3 : a3 * (149627795396180811012426738248441659392 : ℤ) ≤ (2 ^ 16 - 1) * 149627795396180811012426738248441659392 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht4 : a4 * (90231523421928886332655488608040386560 : ℤ) ≤ (2 ^ 16 - 1) * 90231523421928886332655488608040386560 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht5 : a5 * (326428994383815093849548074698563125248 : ℤ) ≤ (2 ^ 16 - 1) * 326428994383815093849548074698563125248 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht6 : a6 * (319014719067607972011178032060826648576 : ℤ) ≤ (2 ^ 16 - 1) * 319014719067607972011178032060826648576 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht7 : a7 * (5192296858534827628530496329220096 : ℤ) ≤ (2 ^ 16 - 1) * 5192296858534827628530496329220096 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have hsum : ((2 ^ 16 - 1 : ℤ) * 53438638232309528389504892708671455233 + (2 ^ 16 - 1) * 308757209259525033004563475165826056192 + (2 ^ 16 - 1) * 161799445547771600964252144911492579328 + (2 ^ 16 - 1) * 149627795396180811012426738248441659392 + (2 ^ 16 - 1) * 90231523421928886332655488608040386560 + (2 ^ 16 - 1) * 326428994383815093849548074698563125248 + (2 ^ 16 - 1) * 319014719067607972011178032060826648576 + (2 ^ 16 - 1) * 5192296858534827628530496329220096 : ℤ) < 272000 * 2 ^ 128 := by norm_num
  linarith [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, hsum]

theorem mul16Ch1_q_bounds (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ)
    (ha0n : 0 ≤ a0) (ha0 : a0 < 2 ^ 16)
    (ha1n : 0 ≤ a1) (ha1 : a1 < 2 ^ 16)
    (ha2n : 0 ≤ a2) (ha2 : a2 < 2 ^ 16)
    (ha3n : 0 ≤ a3) (ha3 : a3 < 2 ^ 16)
    (ha4n : 0 ≤ a4) (ha4 : a4 < 2 ^ 16)
    (ha5n : 0 ≤ a5) (ha5 : a5 < 2 ^ 16)
    (ha6n : 0 ≤ a6) (ha6 : a6 < 2 ^ 16)
    (ha7n : 0 ≤ a7) (ha7 : a7 < 2 ^ 16)
    (ha8n : 0 ≤ a8) (ha8 : a8 < 2 ^ 16)
    (ha9n : 0 ≤ a9) (ha9 : a9 < 2 ^ 16)
    (ha10n : 0 ≤ a10) (ha10 : a10 < 2 ^ 16)
    (ha11n : 0 ≤ a11) (ha11 : a11 < 2 ^ 16)
    (ha12n : 0 ≤ a12) (ha12 : a12 < 2 ^ 16)
    (ha13n : 0 ≤ a13) (ha13 : a13 < 2 ^ 16)
    (ha14n : 0 ≤ a14) (ha14 : a14 < 2 ^ 16)
    (ha15n : 0 ≤ a15) (ha15 : a15 < 2 ^ 14)
    : 0 ≤ mul16QCh1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 ∧ mul16QCh1Z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 < 524000 * 2 ^ 128 := by
  unfold mul16QCh1Z
  refine ⟨by positivity, ?_⟩
  have ht0 : a0 * (64323764613183177041862057485226039389 : ℤ) ≤ (2 ^ 16 - 1) * 64323764613183177041862057485226039389 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht1 : a1 * (104276272987005231187162487029113890867 : ℤ) ≤ (2 ^ 16 - 1) * 104276272987005231187162487029113890867 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht2 : a2 * (299333970088607810391883495238729459784 : ℤ) ≤ (2 ^ 16 - 1) * 299333970088607810391883495238729459784 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht3 : a3 * (212893101819981642394000131368254208441 : ℤ) ≤ (2 ^ 16 - 1) * 212893101819981642394000131368254208441 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht4 : a4 * (244994748918975471370330039979366510737 : ℤ) ≤ (2 ^ 16 - 1) * 244994748918975471370330039979366510737 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht5 : a5 * (92664356416031670082023027212358337505 : ℤ) ≤ (2 ^ 16 - 1) * 92664356416031670082023027212358337505 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht6 : a6 * (172142009983711528077867161780505146771 : ℤ) ≤ (2 ^ 16 - 1) * 172142009983711528077867161780505146771 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht7 : a7 * (117455762645824909843954261773784444928 : ℤ) ≤ (2 ^ 16 - 1) * 117455762645824909843954261773784444928 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht8 : a8 * (53438638232309528389504892708671455233 : ℤ) ≤ (2 ^ 16 - 1) * 53438638232309528389504892708671455233 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht9 : a9 * (308757209259525033004563475165826056192 : ℤ) ≤ (2 ^ 16 - 1) * 308757209259525033004563475165826056192 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht10 : a10 * (161799445547771600964252144911492579328 : ℤ) ≤ (2 ^ 16 - 1) * 161799445547771600964252144911492579328 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht11 : a11 * (149627795396180811012426738248441659392 : ℤ) ≤ (2 ^ 16 - 1) * 149627795396180811012426738248441659392 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht12 : a12 * (90231523421928886332655488608040386560 : ℤ) ≤ (2 ^ 16 - 1) * 90231523421928886332655488608040386560 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht13 : a13 * (326428994383815093849548074698563125248 : ℤ) ≤ (2 ^ 16 - 1) * 326428994383815093849548074698563125248 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht14 : a14 * (319014719067607972011178032060826648576 : ℤ) ≤ (2 ^ 16 - 1) * 319014719067607972011178032060826648576 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have ht15 : a15 * (5192296858534827628530496329220096 : ℤ) ≤ (2 ^ 14 - 1) * 5192296858534827628530496329220096 := Int.mul_le_mul_of_nonneg_right (by omega) (by norm_num)
  have hsum : ((2 ^ 16 - 1 : ℤ) * 64323764613183177041862057485226039389 + (2 ^ 16 - 1) * 104276272987005231187162487029113890867 + (2 ^ 16 - 1) * 299333970088607810391883495238729459784 + (2 ^ 16 - 1) * 212893101819981642394000131368254208441 + (2 ^ 16 - 1) * 244994748918975471370330039979366510737 + (2 ^ 16 - 1) * 92664356416031670082023027212358337505 + (2 ^ 16 - 1) * 172142009983711528077867161780505146771 + (2 ^ 16 - 1) * 117455762645824909843954261773784444928 + (2 ^ 16 - 1) * 53438638232309528389504892708671455233 + (2 ^ 16 - 1) * 308757209259525033004563475165826056192 + (2 ^ 16 - 1) * 161799445547771600964252144911492579328 + (2 ^ 16 - 1) * 149627795396180811012426738248441659392 + (2 ^ 16 - 1) * 90231523421928886332655488608040386560 + (2 ^ 16 - 1) * 326428994383815093849548074698563125248 + (2 ^ 16 - 1) * 319014719067607972011178032060826648576 + (2 ^ 14 - 1) * 5192296858534827628530496329220096 : ℤ) < 524000 * 2 ^ 128 := by norm_num
  linarith [ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, hsum]

def invB128 : ℕ := (((2 ^ 128 : ℕ) : Host)⁻¹).val

private theorem b128_ne_zero_host : ((2 ^ 128 : ℕ) : Host) ≠ 0 := by decide

private theorem invB128_mul : ((invB128 : ℕ) : Host) * ((2 ^ 128 : ℕ) : Host) = 1 := by
  unfold invB128
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ b128_ne_zero_host]

private theorem mul_invB128 : ((2 ^ 128 : ℕ) : Host) * ((invB128 : ℕ) : Host) = 1 := by
  rw [mul_comm, invB128_mul]

private theorem int_eq_zero_of_zmod_and_abs128 {z : ℤ}
    (hz : (z : Host) = 0) (habs : |z| < (scalarPrime : ℤ)) : z = 0 := by
  have hdvd : (scalarPrime : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z scalarPrime).mp hz
  by_contra hne
  have hle : (scalarPrime : ℤ) ≤ |z| := Int.le_abs_of_dvd hne hdvd
  omega

private theorem carry_step_128 {d O c : ℤ}
    (heq : ((invB128 : ℕ) : Host) * ((d : Host) + ((2 ^ 128 * O : ℤ) : Host)) = (c : Host))
    (hbound : |d + 2 ^ 128 * O - 2 ^ 128 * c| < (scalarPrime : ℤ)) :
    d = 2 ^ 128 * (c - O) := by
  have h1 := congrArg (fun z : Host => ((2 ^ 128 : ℕ) : Host) * z) heq
  simp only [← mul_assoc, mul_invB128, one_mul] at h1
  have hz : ((d + 2 ^ 128 * O - 2 ^ 128 * c : ℤ) : Host) = 0 := by
    push_cast at h1 ⊢
    linear_combination h1
  have h0 := int_eq_zero_of_zmod_and_abs128 hz hbound
  omega
def check2Carry2_128 (c0Bits c1Bits : ℕ) (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime)
    (ch0 ch1 : Wire) : Circuit Host Unit := do
  let c0_u := constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))
  let _ ← compactBits c0Bits hm0 c0_u
  let c1_u := constWire invB128 * (ch1 + (c0_u - constWire (2 ^ (c0Bits - 1))) + constWire (2 ^ (128 + c1Bits - 1)))
  let _ ← compactBits c1Bits hm1 c1_u
  return ()

instance check2Carry2_128Cost (c0Bits c1Bits : ℕ) (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime)
    (ch0 ch1 : Wire) :
    Cost.HasCost (check2Carry2_128 c0Bits c1Bits hm0 hm1 ch0 ch1) ⟨(c0Bits - 1) + (c1Bits - 1), (c0Bits - 1 + 1) + (c1Bits - 1 + 1)⟩ := by
  unfold check2Carry2_128; infer_instance

instance check2Carry2_128Meta (c0Bits c1Bits : ℕ) (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime)
    (ch0 ch1 : Wire) :
    Metadata.Facts (check2Carry2_128 c0Bits c1Bits hm0 hm1 ch0 ch1) := by
  unfold check2Carry2_128; infer_instance

theorem check2Carry2_128_checked {aff : Prop} (c0Bits c1Bits : ℕ)
    (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime) (ch0 ch1 : Wire)
    (h0 : aff → Affine ch0) (h1 : aff → Affine ch1) :
    Shape.Checked aff (check2Carry2_128 c0Bits c1Bits hm0 hm1 ch0 ch1) (fun _ => True) := by
  unfold check2Carry2_128
  have hc0 : aff → Affine (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))) := fun h =>
    (Affine.add (h0 h) (Affine.const _)).fconst_mul _
  have hc1 : aff → Affine (constWire invB128 * (ch1 + (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1))) - constWire (2 ^ (c0Bits - 1))) + constWire (2 ^ (128 + c1Bits - 1)))) := fun h =>
    (Affine.add (Affine.add (h1 h) (Affine.sub (hc0 h) (Affine.const _))) (Affine.const _)).fconst_mul _
  apply Shape.Checked.bind (CrtCore.compactBits_checked c0Bits hm0 _ hc0)
  intro _ _
  apply Shape.Checked.bind (CrtCore.compactBits_checked c1Bits hm1 _ hc1)
  intro _ _
  exact Shape.Checked.pure () (fun _ => trivial)

theorem check2Carry2_128_safe {n : Nat} (c0Bits c1Bits : ℕ)
    (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime) {ch0 ch1 : Wire}
    (h0 : Access.Reads n ch0) (h1 : Access.Reads n ch1) :
    Access.Safe n (check2Carry2_128 c0Bits c1Bits hm0 hm1 ch0 ch1) (fun _ _ => True) := by
  unfold check2Carry2_128
  have hc0 : Access.Reads n (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))) :=
    Access.times (Access.constReads n _) (Access.plus h0 (Access.constReads n _))
  apply Access.Safe.bind (CrtCore.compactBits_safe c0Bits hm0 hc0)
  intro k1 hk1 _ _
  have hc1 : Access.Reads k1 (constWire invB128 * (ch1 + (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1))) - constWire (2 ^ (c0Bits - 1))) + constWire (2 ^ (128 + c1Bits - 1)))) :=
    Access.times (Access.constReads k1 _)
      (Access.plus (Access.plus (Access.readsLater h1 hk1) (Access.minus (Access.readsLater hc0 hk1) (Access.constReads k1 _))) (Access.constReads k1 _))
  apply Access.Safe.bind (CrtCore.compactBits_safe c1Bits hm1 hc1)
  intro k2 _ _ _
  exact Access.Safe.pure () (fun _ _ => trivial)

theorem check2Carry2_128_sound (env : Environment Host) (c0Bits c1Bits : ℕ)
    (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime)
    (ch0 ch1 : Wire) (ch0_z ch1_z : ℤ)
    (hc0_pos : 1 ≤ c0Bits) (hc1_pos : 1 ≤ c1Bits) (hc0_le : c0Bits ≤ 80) (hc1_le : c1Bits ≤ 80)
    (h0 : ch0.eval env = (ch0_z : Host)) (h1 : ch1.eval env = (ch1_z : Host))
    (hb0 : |ch0_z| < 2 ^ (128 + c0Bits - 1))
    (hb1 : |ch1_z| + 2 ^ (c0Bits - 1) < 2 ^ (128 + c1Bits - 1)) :
    soundJudge env (check2Carry2_128 c0Bits c1Bits hm0 hm1 ch0 ch1) (fun _ =>
      (2 ^ 256 : ℤ) ∣ ch0_z + 2 ^ 128 * ch1_z) := by
  unfold check2Carry2_128
  have h128_eq0 : 128 + c0Bits - 1 = 128 + (c0Bits - 1) := by omega
  have h128_eq1 : 128 + c1Bits - 1 = 128 + (c1Bits - 1) := by omega
  have hpow_split0 : (2 ^ (128 + c0Bits - 1) : ℤ) = 2 ^ 128 * 2 ^ (c0Bits - 1) := by
    rw [h128_eq0, pow_add]
  have hpow_split1 : (2 ^ (128 + c1Bits - 1) : ℤ) = 2 ^ 128 * 2 ^ (c1Bits - 1) := by
    rw [h128_eq1, pow_add]
  have hpow_c0Bits : (2 ^ c0Bits : ℤ) = 2 * 2 ^ (c0Bits - 1) := by
    have : c0Bits = (c0Bits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow_c1Bits : (2 ^ c1Bits : ℤ) = 2 * 2 ^ (c1Bits - 1) := by
    have : c1Bits = (c1Bits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h3_lt0 : (3 : ℤ) * 2 ^ (128 + c0Bits - 1) < (scalarPrime : ℤ) := by
    have hle : 128 + c0Bits - 1 ≤ 207 := by omega
    have h2 : (2 ^ (128 + c0Bits - 1) : ℤ) ≤ 2 ^ 207 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    have h3 : (3 : ℤ) * 2 ^ 207 < scalarPrime := by norm_num [scalarPrime]
    linarith
  have h3_lt1 : (3 : ℤ) * 2 ^ (128 + c1Bits - 1) < (scalarPrime : ℤ) := by
    have hle : 128 + c1Bits - 1 ≤ 207 := by omega
    have h2 : (2 ^ (128 + c1Bits - 1) : ℤ) ≤ 2 ^ 207 := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hle
    have h3 : (3 : ℤ) * 2 ^ 207 < scalarPrime := by norm_num [scalarPrime]
    linarith
  apply soundJudge.bind (CrtCore.compactBits_sound env c0Bits hm0 _)
  intro _ ⟨hc0_lt, _⟩
  apply soundJudge.bind (CrtCore.compactBits_sound env c1Bits hm1 _)
  intro _ ⟨hc1_lt, _⟩
  apply soundJudge.pure ()
  set c0_u := (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))).eval env
  set c1_u := (constWire invB128 * (ch1 + (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1))) - constWire (2 ^ (c0Bits - 1))) + constWire (2 ^ (128 + c1Bits - 1)))).eval env
  have heq0 : ((invB128 : ℕ) : Host) * ((ch0_z : Host) + ((2 ^ 128 * (2 ^ (c0Bits - 1) : ℤ) : ℤ) : Host)) =
      ((c0_u.val : ℤ) : Host) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [c0_u]
    simp only [Expression.eval, constWire, h0]
    rw [← hpow_split0]; simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  have hc0_bound : |ch0_z + 2 ^ 128 * (2 ^ (c0Bits - 1) : ℤ) - 2 ^ 128 * (c0_u.val : ℤ)| < (scalarPrime : ℤ) := by
    have hc0_z : (c0_u.val : ℤ) < 2 ^ c0Bits := by exact_mod_cast hc0_lt
    have hc0_nn : (0 : ℤ) ≤ c0_u.val := Int.natCast_nonneg _
    rw [abs_lt] at hb0 ⊢
    have hprod_lt : (2 ^ 128 : ℤ) * (c0_u.val : ℤ) < 2 * 2 ^ (128 + c0Bits - 1) := by
      have h1 : (2 ^ 128 : ℤ) * (c0_u.val : ℤ) < 2 ^ 128 * 2 ^ c0Bits :=
        mul_lt_mul_of_pos_left hc0_z (by positivity)
      rw [hpow_c0Bits] at h1; rw [hpow_split0]; linear_combination h1
    have hprod_nn : (0 : ℤ) ≤ (2 ^ 128 : ℤ) * (c0_u.val : ℤ) := by positivity
    constructor <;> linarith only [hb0.1, hb0.2, hprod_lt, hprod_nn, h3_lt0, hpow_split0]
  have hch0_eq : ch0_z = 2 ^ 128 * ((c0_u.val : ℤ) - 2 ^ (c0Bits - 1)) :=
    carry_step_128 heq0 hc0_bound
  set c0_z : ℤ := (c0_u.val : ℤ) - 2 ^ (c0Bits - 1)
  have hc0_abs : |c0_z| ≤ 2 ^ (c0Bits - 1) := by
    have hc0_z : (c0_u.val : ℤ) < 2 ^ c0Bits := by exact_mod_cast hc0_lt
    have hc0_nn : (0 : ℤ) ≤ c0_u.val := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> linarith only [hc0_z, hc0_nn, hpow_c0Bits]
  have heq1 : ((invB128 : ℕ) : Host) * (((ch1_z + c0_z : ℤ) : Host) + ((2 ^ 128 * (2 ^ (c1Bits - 1) : ℤ) : ℤ) : Host)) =
      ((c1_u.val : ℤ) : Host) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    dsimp only [c1_u]
    have hc0_cast : (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))).eval env = (c0_u.val : Host) :=
      (ZMod.natCast_zmod_val c0_u).symm
    have hsub_eval (a b : Wire) : (a - b).eval env = a.eval env - b.eval env := by (conv_lhs => simp only [HSub.hSub, Sub.sub, Expression.eval]); ring
    simp only [Expression.eval, constWire, hsub_eval] at hc0_cast ⊢
    rw [h1, hc0_cast, ← hpow_split1]
    dsimp only [c0_z]; push_cast; rw [ZMod.natCast_zmod_val]
  have hc1_bound : |(ch1_z + c0_z) + 2 ^ 128 * (2 ^ (c1Bits - 1) : ℤ) - 2 ^ 128 * (c1_u.val : ℤ)| < (scalarPrime : ℤ) := by
    have hc1_z : (c1_u.val : ℤ) < 2 ^ c1Bits := by exact_mod_cast hc1_lt
    have hc1_nn : (0 : ℤ) ≤ c1_u.val := Int.natCast_nonneg _
    rw [abs_lt] at ⊢
    have hch1_c0 : |ch1_z + c0_z| < 2 ^ (128 + c1Bits - 1) :=
      lt_of_le_of_lt (abs_add_le ch1_z c0_z) (by linarith only [hb1, hc0_abs])
    rw [abs_lt] at hch1_c0
    have hprod_lt : (2 ^ 128 : ℤ) * (c1_u.val : ℤ) < 2 * 2 ^ (128 + c1Bits - 1) := by
      have h1 : (2 ^ 128 : ℤ) * (c1_u.val : ℤ) < 2 ^ 128 * 2 ^ c1Bits :=
        mul_lt_mul_of_pos_left hc1_z (by positivity)
      rw [hpow_c1Bits] at h1; rw [hpow_split1]; linear_combination h1
    have hprod_nn : (0 : ℤ) ≤ (2 ^ 128 : ℤ) * (c1_u.val : ℤ) := by positivity
    constructor <;> linarith only [hch1_c0.1, hch1_c0.2, hprod_lt, hprod_nn, h3_lt1, hpow_split1]
  have hch1_eq : ch1_z + c0_z = 2 ^ 128 * ((c1_u.val : ℤ) - 2 ^ (c1Bits - 1)) :=
    carry_step_128 heq1 hc1_bound
  refine ⟨(c1_u.val : ℤ) - 2 ^ (c1Bits - 1), ?_⟩
  linear_combination hch0_eq + 2 ^ 128 * hch1_eq

theorem check2Carry2_128_complete (env : ProverEnvironment Host) (c0Bits c1Bits : ℕ)
    (hm0 : 2 ^ c0Bits < scalarPrime) (hm1 : 2 ^ c1Bits < scalarPrime)
    (ch0 ch1 : Wire) (ch0_z ch1_z : ℤ)
    (hc0_pos : 1 ≤ c0Bits) (hc1_pos : 1 ≤ c1Bits)
    (h0 : ch0.eval env.toEnvironment = (ch0_z : Host)) (h1 : ch1.eval env.toEnvironment = (ch1_z : Host))
    (hb0 : |ch0_z| < 2 ^ (128 + c0Bits - 1))
    (hb1 : |ch1_z| + 2 ^ (c0Bits - 1) < 2 ^ (128 + c1Bits - 1))
    (hdvd : (2 ^ 256 : ℤ) ∣ ch0_z + 2 ^ 128 * ch1_z) :
    completeJudge env (check2Carry2_128 c0Bits c1Bits hm0 hm1 ch0 ch1) (fun _ => True) := by
  unfold check2Carry2_128
  have h128_eq0 : 128 + c0Bits - 1 = 128 + (c0Bits - 1) := by omega
  have h128_eq1 : 128 + c1Bits - 1 = 128 + (c1Bits - 1) := by omega
  have hpow_split0 : (2 ^ (128 + c0Bits - 1) : ℤ) = 2 ^ 128 * 2 ^ (c0Bits - 1) := by
    rw [h128_eq0, pow_add]
  have hpow_split1 : (2 ^ (128 + c1Bits - 1) : ℤ) = 2 ^ 128 * 2 ^ (c1Bits - 1) := by
    rw [h128_eq1, pow_add]
  have hpow_c0Bits : (2 ^ c0Bits : ℤ) = 2 * 2 ^ (c0Bits - 1) := by
    have : c0Bits = (c0Bits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow_c1Bits : (2 ^ c1Bits : ℤ) = 2 * 2 ^ (c1Bits - 1) := by
    have : c1Bits = (c1Bits - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  obtain ⟨c1_z, hc1_eq⟩ := hdvd
  have h256 : (2 ^ 256 : ℤ) = 2 ^ 128 * 2 ^ 128 := by norm_num
  have hdvd0 : (2 ^ 128 : ℤ) ∣ ch0_z := by
    refine ⟨2 ^ 128 * c1_z - ch1_z, ?_⟩
    linear_combination hc1_eq - c1_z * h256
  obtain ⟨c0_z, hc0_eq⟩ := hdvd0
  have hc0_abs : |c0_z| < 2 ^ (c0Bits - 1) := by
    rw [hc0_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 128), hpow_split0] at hb0
    exact lt_of_mul_lt_mul_left hb0 (by positivity)
  have hch1_eq : ch1_z + c0_z = 2 ^ 128 * c1_z := by
    have : (2 ^ 128 : ℤ) * (ch1_z + c0_z) = (2 ^ 128 : ℤ) * (2 ^ 128 * c1_z) := by
      linear_combination hc1_eq - hc0_eq - c1_z * h256
    exact mul_left_cancel₀ (by positivity) this
  have hc1_abs : |c1_z| < 2 ^ (c1Bits - 1) := by
    have hlt : |ch1_z + c0_z| < 2 ^ (128 + c1Bits - 1) :=
      lt_of_le_of_lt (abs_add_le ch1_z c0_z) (by linarith only [hb1, hc0_abs])
    rw [hch1_eq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ 128), hpow_split1] at hlt
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  set c0_u_nat : ℕ := (c0_z + 2 ^ (c0Bits - 1)).toNat
  set c1_u_nat : ℕ := (c1_z + 2 ^ (c1Bits - 1)).toNat
  have hc0_u_lt : c0_u_nat < 2 ^ c0Bits := by
    rw [abs_lt] at hc0_abs
    have : (c0_u_nat : ℤ) < 2 ^ c0Bits := by dsimp only [c0_u_nat]; linarith [Int.toNat_of_nonneg (by linarith : 0 ≤ c0_z + 2 ^ (c0Bits - 1))]
    exact_mod_cast this
  have hc1_u_lt : c1_u_nat < 2 ^ c1Bits := by
    rw [abs_lt] at hc1_abs
    have : (c1_u_nat : ℤ) < 2 ^ c1Bits := by dsimp only [c1_u_nat]; linarith [Int.toNat_of_nonneg (by linarith : 0 ≤ c1_z + 2 ^ (c1Bits - 1))]
    exact_mod_cast this
  have hc0_u_cast : (c0_u_nat : ℤ) = c0_z + 2 ^ (c0Bits - 1) := by
    rw [abs_lt] at hc0_abs; dsimp only [c0_u_nat]; omega
  have hc1_u_cast : (c1_u_nat : ℤ) = c1_z + 2 ^ (c1Bits - 1) := by
    rw [abs_lt] at hc1_abs; dsimp only [c1_u_nat]; omega
  have hc0_eval : (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))).eval env.toEnvironment = (c0_u_nat : Host) := by
    simp only [Expression.eval, constWire, h0]
    have hsum : (ch0_z : Host) + ((2 ^ (128 + c0Bits - 1) : ℕ) : Host) = ((2 ^ 128 : ℕ) : Host) * (c0_u_nat : Host) := by
      have hz : ch0_z + (2 ^ (128 + c0Bits - 1) : ℤ) = 2 ^ 128 * (c0_u_nat : ℤ) := by
        rw [hc0_eq, hpow_split0, hc0_u_cast]; ring
      have := congrArg (fun z : ℤ => (z : Host)) hz
      simpa using this
    rw [hsum, ← mul_assoc, invB128_mul, one_mul]
  have hc0_val_lt : ((constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1)))).eval env.toEnvironment).val < 2 ^ c0Bits := by
    rw [hc0_eval, ZMod.val_natCast_of_lt (lt_trans hc0_u_lt hm0)]; exact hc0_u_lt
  have hc1_eval : (constWire invB128 * (ch1 + (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1))) - constWire (2 ^ (c0Bits - 1))) + constWire (2 ^ (128 + c1Bits - 1)))).eval env.toEnvironment = (c1_u_nat : Host) := by
    have hsub_eval (a b : Wire) : (a - b).eval env.toEnvironment = a.eval env.toEnvironment - b.eval env.toEnvironment := by (conv_lhs => simp only [HSub.hSub, Sub.sub, Expression.eval]); ring
    simp only [Expression.eval, constWire, hsub_eval] at hc0_eval ⊢
    rw [h1, hc0_eval]
    have hsum : (ch1_z : Host) + ((c0_u_nat : Host) - ((2 ^ (c0Bits - 1) : ℕ) : Host)) + ((2 ^ (128 + c1Bits - 1) : ℕ) : Host) =
        ((2 ^ 128 : ℕ) : Host) * (c1_u_nat : Host) := by
      have hz : ch1_z + ((c0_u_nat : ℤ) - 2 ^ (c0Bits - 1)) + 2 ^ (128 + c1Bits - 1) = 2 ^ 128 * (c1_u_nat : ℤ) := by
        rw [hc0_u_cast, hc1_u_cast, hpow_split1]; linear_combination hch1_eq
      have := congrArg (fun z : ℤ => (z : Host)) hz
      simpa using this
    rw [hsum, ← mul_assoc, invB128_mul, one_mul]
  have hc1_val_lt : ((constWire invB128 * (ch1 + (constWire invB128 * (ch0 + constWire (2 ^ (128 + c0Bits - 1))) - constWire (2 ^ (c0Bits - 1))) + constWire (2 ^ (128 + c1Bits - 1)))).eval env.toEnvironment).val < 2 ^ c1Bits := by
    rw [hc1_eval, ZMod.val_natCast_of_lt (lt_trans hc1_u_lt hm1)]; exact hc1_u_lt
  apply completeJudge.bind (CrtCore.compactBits_complete env c0Bits hm0 _ hc0_val_lt)
  intro _ _
  apply completeJudge.bind (CrtCore.compactBits_complete env c1Bits hm1 _ hc1_val_lt)
  intro _ _
  exact completeJudge.pure () trivial


end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt16X3
