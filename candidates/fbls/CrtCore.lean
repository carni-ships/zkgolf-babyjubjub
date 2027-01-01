import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Structure
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitnessLeaves
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Correctness
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Metadata
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.LimbCost

/-! Core 3-limb `(85, 85, 84)` representation and generic `toBits` / CRT primitives
for BabyJubJub fixed-base scalar multiplication over BLS12-381 Fr. -/

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore

open Specs.BLS12381Fr
open Specs.BabyJubJub (Fq)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape

abbrev Limb3 := Wire × Wire × Wire

def pack3 (x : Limb3) : Wire :=
  x.1 + constWire (2 ^ 85) * x.2.1 + constWire (2 ^ 170) * x.2.2

def constLimb3 (n : ℕ) : Limb3 :=
  (constWire (n % 2 ^ 85), constWire ((n / 2 ^ 85) % 2 ^ 85), constWire (n / 2 ^ 170))

def Limb3At (env : Environment Host) (x : Limb3) (v : ℕ) : Prop :=
  (x.1.eval env).val < 2 ^ 85 ∧
  (x.2.1.eval env).val < 2 ^ 85 ∧
  (x.2.2.eval env).val < 2 ^ 84 ∧
  v < 2 ^ 254 ∧
  (x.1.eval env).val + 2 ^ 85 * (x.2.1.eval env).val + 2 ^ 170 * (x.2.2.eval env).val = v

def Limb3Affine (x : Limb3) : Prop :=
  Affine x.1 ∧ Affine x.2.1 ∧ Affine x.2.2

def Limb3Reads (n : ℕ) (x : Limb3) : Prop :=
  Access.Reads n x.1 ∧ Access.Reads n x.2.1 ∧ Access.Reads n x.2.2

theorem Limb3Reads_later {n k : ℕ} {x : Limb3} (hx : Limb3Reads n x) (hk : n ≤ k) :
    Limb3Reads k x :=
  ⟨Access.readsLater hx.1 hk, Access.readsLater hx.2.1 hk, Access.readsLater hx.2.2 hk⟩

theorem constLimb3_affine (n : ℕ) : Limb3Affine (constLimb3 n) :=
  ⟨Affine.const _, Affine.const _, Affine.const _⟩

theorem constLimb3_reads (k n : ℕ) : Limb3Reads k (constLimb3 n) :=
  ⟨Access.constReads k _, Access.constReads k _, Access.constReads k _⟩

theorem pack3_affine (x : Limb3) (hx : Limb3Affine x) : Affine (pack3 x) :=
  (hx.1.add (hx.2.1.fconst_mul _)).add (hx.2.2.fconst_mul _)

theorem pack3_reads {n : ℕ} {x : Limb3} (hx : Limb3Reads n x) : Access.Reads n (pack3 x) :=
  Access.plus (Access.plus hx.1 (Access.times (Access.constReads n _) hx.2.1))
    (Access.times (Access.constReads n _) hx.2.2)

theorem constLimb3_at (env : Environment Host) (n : ℕ) (hn : n < 2 ^ 254) :
    Limb3At env (constLimb3 n) n := by
  have h1 : n % 2 ^ 85 < 2 ^ 85 := Nat.mod_lt _ (by decide)
  have h2 : (n / 2 ^ 85) % 2 ^ 85 < 2 ^ 85 := Nat.mod_lt _ (by decide)
  have h3 : n / 2 ^ 170 < 2 ^ 84 := by omega
  have hp1 : n % 2 ^ 85 < scalarPrime := lt_trans h1 (by decide)
  have hp2 : (n / 2 ^ 85) % 2 ^ 85 < scalarPrime := lt_trans h2 (by decide)
  have hp3 : n / 2 ^ 170 < scalarPrime := lt_trans h3 (by decide)
  simp only [Limb3At, constLimb3, constWire, circuit_norm]
  rw [ZMod.val_natCast_of_lt hp1, ZMod.val_natCast_of_lt hp2, ZMod.val_natCast_of_lt hp3]
  refine ⟨h1, h2, h3, hn, ?_⟩
  omega

theorem pack3_eval_of_at (env : Environment Host) (x : Limb3) (v : ℕ) (hx : Limb3At env x v) :
    (pack3 x).eval env = (v : Host) := by
  rcases hx with ⟨h0, h1, h2, _, hv⟩
  simp only [pack3, constWire, circuit_norm]
  have h0' : (x.1.eval env) = ((x.1.eval env).val : Host) := (ZMod.natCast_zmod_val _).symm
  have h1' : (x.2.1.eval env) = ((x.2.1.eval env).val : Host) := (ZMod.natCast_zmod_val _).symm
  have h2' : (x.2.2.eval env) = ((x.2.2.eval env).val : Host) := (ZMod.natCast_zmod_val _).symm
  rw [← hv]
  push_cast
  rw [← h0', ← h1', ← h2']

/-! ### Generic `toBits` wrappers for arbitrary bit width `m` (`2^m < scalarPrime`) -/

instance toBitsCost (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire) :
    Cost.HasCost (Gadgets.toBits m hm x) ⟨m, m + 1⟩ :=
  ⟨LimbCost.costIs_toBits_sub m hm x⟩

instance toBitsMeta (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire) :
    Metadata.Facts (Gadgets.toBits m hm x) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]
  all_goals unfold_formal_circuit_consts; simp only [circuit_norm, seval]

theorem toBits_checked {aff : Prop} (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire)
    (hx : aff → Affine x) :
    Shape.Checked aff (Gadgets.toBits m hm x) (fun v => ∀ i : Fin m, Affine v[i]) where
  rank ha := BigIntShape.isR1CS_toBits_sub m hm x (hx ha)
  ir := BigIntShape.usesIR_toBits_sub m hm x
  output n _ := fun i => (affineW_varFromOffset m n) i.val i.isLt

theorem toBits_safe {n : Nat} (m : ℕ) (hm : 2 ^ m < scalarPrime) {x : Wire}
    (hx : Access.Reads n x) :
    Access.Safe n (Gadgets.toBits m hm x) (fun k v => ∀ i : Fin m, Access.Reads k v[i]) := by
  intro k hk
  constructor
  · have hcw := FormalCircuitBase.computableWitnesses_implies
        (toBitsComputableWitnesses (p := scalarPrime) m hm)
        k x (by
          intro e e' he
          simpa only [circuit_norm] using (Access.readsLater hx hk) e e' he)
    intro e e'
    change FlatOperation.forAll k _
        (((Gadgets.toBits m hm).toSubcircuit k x).ops.toFlat) ∧ True
    constructor
    · unfold GeneralFormalCircuit.toSubcircuit GeneralFormalCircuit.WithHint.toSubcircuit
      rw [Operations.toNested_toFlat, Operations.forAll_toFlat_iff]
      exact hcw e e'
    · trivial
  · intro i e e' he
    have hout : (Gadgets.toBits m hm x).output k =
        Vector.mapRange m (fun j => (var ⟨k + j⟩ : Wire)) := by
      simp only [circuit_norm, Gadgets.toBits]
    have hw : ((Gadgets.toBits m hm x).output k)[i] = (var ⟨k + i.val⟩ : Wire) :=
      hout ▸ Vector.getElem_mapRange i.val i.isLt
    change (((Gadgets.toBits m hm x).output k)[i]).eval e.toEnvironment =
      (((Gadgets.toBits m hm x).output k)[i]).eval e'.toEnvironment
    rw [hw]
    apply he
    have hlen : (Gadgets.toBits m hm x).localLength k = m := by
      simp only [circuit_norm, Gadgets.toBits]
    rw [hlen]
    change k + i.val < k + m
    omega

theorem toBits_sound (env : Environment Host) (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire) :
    soundJudge env (Gadgets.toBits m hm x)
      (fun bits => (x.eval env).val < 2 ^ m ∧
        bits.map (Expression.eval env) = Utils.Bits.fieldToBits m (x.eval env)) := by
  intro n h
  simp only [circuit_norm, Gadgets.toBits] at h ⊢
  exact h

theorem toBits_complete (env : ProverEnvironment Host) (m : ℕ) (hm : 2 ^ m < scalarPrime)
    (x : Wire) (hx : (x.eval env.toEnvironment).val < 2 ^ m) :
    completeJudge env (Gadgets.toBits m hm x)
      (fun bits =>
        bits.map (Expression.eval env.toEnvironment) = Utils.Bits.fieldToBits m (x.eval env.toEnvironment)) := by
  intro n h
  simp only [circuit_norm, Gadgets.toBits] at h ⊢
  exact ⟨(h hx).2, hx⟩

/-! ### Bit-sum helper for recombining `len` bits into a limb -/

def bitsSum {m : ℕ} (bits : Vector Wire m) (off len : ℕ) : Wire :=
  Fin.foldl len (fun sum j => sum + constWire (2 ^ j.val) * (bits[off + j.val]?).getD 0) 0

theorem bitsSum_affine {m : ℕ} (bits : Vector Wire m) (off len : ℕ)
    (hb : ∀ i : Fin m, Affine bits[i]) : Affine (bitsSum bits off len) := by
  apply affine_finFoldl' _ _ Affine.zero
  intro z j hz
  apply hz.add
  apply Affine.fconst_mul
  by_cases h : off + j.val < m
  · simpa [h] using hb ⟨off + j.val, h⟩
  · simpa [h] using (Affine.zero (F := Host))

theorem bitsSum_reads {n m : ℕ} (bits : Vector Wire m) (off len : ℕ)
    (hb : ∀ i : Fin m, Access.Reads n bits[i]) : Access.Reads n (bitsSum bits off len) := by
  apply Access.foldReads _ _ (Access.constReads n 0)
  intro z j hz
  apply Access.plus hz
  apply Access.times (Access.constReads n _)
  by_cases h : off + j.val < m
  · simpa [h] using hb ⟨off + j.val, h⟩
  · simpa [h] using (show Access.Reads n (0 : Wire) from fun _ _ _ => rfl)

theorem bitsSum_eval {m : ℕ} (env : Environment Host) (bits : Vector Wire m)
    (v : Host) (_hv : v.val < 2 ^ m)
    (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits m v)
    (off len : ℕ) (hlen : off + len ≤ m) (hlen_lt : 2 ^ len < scalarPrime) :
    ((bitsSum bits off len).eval env).val = (v.val / 2 ^ off) % 2 ^ len ∧
    (bitsSum bits off len).eval env = (((v.val / 2 ^ off) % 2 ^ len : ℕ) : Host) := by
  have hbit : ∀ (j : ℕ), off + j < m →
      ((bits[off + j]?).getD 0).eval env = (if v.val.testBit (off + j) then (1 : Host) else 0) := by
    intro j hj
    have hidx : off + j < m := hj
    simp only [Vector.getElem?_eq_getElem hidx, Option.getD_some]
    have hm' := congrArg (fun u : Vector Host m => u[off + j]) hb
    simp only [Vector.getElem_map] at hm'
    rw [hm', Utils.Bits.getElem_fieldToBits]
    have hdiv : (v.val >>> (off + j)) % 2 = if v.val.testBit (off + j) then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      rcases Nat.mod_two_eq_zero_or_one (v.val / 2 ^ (off + j)) with h | h <;> simp [h]
    rw [hdiv]
    split_ifs <;> simp
  have hfold : ∀ (k : ℕ) (hk : off + k ≤ m),
      Expression.eval env (Fin.foldl k (fun sum (j : Fin k) => sum + constWire (2 ^ j.val) * (bits[off + j.val]?).getD 0) 0) =
        (((v.val / 2 ^ off) % 2 ^ k : ℕ) : Host) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Fin.foldl_zero, Nat.pow_zero, Nat.mod_one, Nat.cast_zero]
      rfl
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      have ihk := ih (by omega)
      have hbk := hbit k (by omega)
      change Expression.eval env (Fin.foldl k (fun sum (j : Fin k) => sum + constWire (2 ^ j.val) * (bits[off + j.val]?).getD 0) 0) +
          Expression.eval env (constWire (2 ^ k)) * Expression.eval env ((bits[off + k]?).getD 0) =
        (((v.val / 2 ^ off) % 2 ^ (k + 1) : ℕ) : Host)
      rw [ihk, hbk]
      simp only [constWire, circuit_norm]
      have hmod : (v.val / 2 ^ off) % 2 ^ (k + 1) =
          (v.val / 2 ^ off) % 2 ^ k + 2 ^ k * (if v.val.testBit (off + k) then 1 else 0) := by
        have hbitk : (v.val / 2 ^ off / 2 ^ k) % 2 = if v.val.testBit (off + k) then 1 else 0 := by
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (v.val / 2 ^ (off + k)) with h | h <;> simp [h]
        rw [← hbitk, Nat.pow_succ, Nat.mod_mul]
      rw [hmod]
      push_cast
      split_ifs <;> ring
  have heq : (bitsSum bits off len).eval env = (((v.val / 2 ^ off) % 2 ^ len : ℕ) : Host) := by
    exact hfold len hlen
  have hlt : (v.val / 2 ^ off) % 2 ^ len < scalarPrime :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos len)) hlen_lt
  refine ⟨?_, heq⟩
  rw [heq, ZMod.val_natCast_of_lt hlt]

/-! ### Unpack a 254-bit wire into `Limb3` -/

def unpack3 (x : Wire) : Circuit Host Limb3 := do
  let bits ← Gadgets.toBits 254 (by decide) x
  return (bitsSum bits 0 85, bitsSum bits 85 85, bitsSum bits 170 84)

instance unpack3Cost (x : Wire) : Cost.HasCost (unpack3 x) ⟨254, 255⟩ := by
  unfold unpack3
  infer_instance

instance unpack3Meta (x : Wire) : Metadata.Facts (unpack3 x) := by
  unfold unpack3
  infer_instance

theorem unpack3_checked {aff : Prop} (x : Wire) (hx : aff → Affine x) :
    Shape.Checked aff (unpack3 x) Limb3Affine := by
  unfold unpack3
  apply Shape.Checked.bind (toBits_checked 254 (by decide) x hx)
  intro bits hbits
  exact Shape.Checked.pure _ fun h =>
    ⟨bitsSum_affine bits 0 85 (hbits h),
     bitsSum_affine bits 85 85 (hbits h),
     bitsSum_affine bits 170 84 (hbits h)⟩

theorem unpack3_safe {n : Nat} {x : Wire} (hx : Access.Reads n x) :
    Access.Safe n (unpack3 x) Limb3Reads := by
  unfold unpack3
  apply Access.Safe.bind (toBits_safe 254 (by decide) hx)
  intro k _ bits hbits
  exact Access.Safe.pure _ fun m hm =>
    ⟨bitsSum_reads bits 0 85 (fun i => Access.readsLater (hbits i) hm),
     bitsSum_reads bits 85 85 (fun i => Access.readsLater (hbits i) hm),
     bitsSum_reads bits 170 84 (fun i => Access.readsLater (hbits i) hm)⟩

theorem unpack3_sound (env : Environment Host) (x : Wire) :
    soundJudge env (unpack3 x) (fun r => Limb3At env r (x.eval env).val) := by
  unfold unpack3
  apply soundJudge.bind (toBits_sound env 254 (by decide) x)
  intro bits ⟨hxlt, hbits⟩
  apply soundJudge.pure
  have h0 := (bitsSum_eval env bits (x.eval env) hxlt hbits 0 85 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env bits (x.eval env) hxlt hbits 85 85 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env bits (x.eval env) hxlt hbits 170 84 (by omega) (by decide)).1
  simp only [Nat.pow_zero, Nat.div_one] at h0
  refine ⟨?_, ?_, ?_, hxlt, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by decide)
  · rw [h1]; exact Nat.mod_lt _ (by decide)
  · rw [h2]; exact Nat.mod_lt _ (by decide)
  · rw [h0, h1, h2]
    have hdiv : (x.eval env).val / 2 ^ 170 < 2 ^ 84 := by omega
    rw [Nat.mod_eq_of_lt hdiv]
    omega

theorem unpack3_complete (env : ProverEnvironment Host) (x : Wire)
    (hx : (x.eval env.toEnvironment).val < 2 ^ 254) :
    completeJudge env (unpack3 x)
      (fun r => Limb3At env.toEnvironment r (x.eval env.toEnvironment).val) := by
  unfold unpack3
  apply completeJudge.bind (toBits_complete env 254 (by decide) x hx)
  intro bits hbits
  apply completeJudge.pure
  have h0 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hbits 0 85 (by omega) (by decide)).1
  have h1 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hbits 85 85 (by omega) (by decide)).1
  have h2 := (bitsSum_eval env.toEnvironment bits (x.eval env.toEnvironment) hx hbits 170 84 (by omega) (by decide)).1
  simp only [Nat.pow_zero, Nat.div_one] at h0
  refine ⟨?_, ?_, ?_, hx, ?_⟩
  · rw [h0]; exact Nat.mod_lt _ (by decide)
  · rw [h1]; exact Nat.mod_lt _ (by decide)
  · rw [h2]; exact Nat.mod_lt _ (by decide)
  · rw [h0, h1, h2]
    have hdiv : (x.eval env.toEnvironment).val / 2 ^ 170 < 2 ^ 84 := by omega
    rw [Nat.mod_eq_of_lt hdiv]
    omega

/-! ### Canonical `< q` check for a `Limb3` (already `< 2^254`) -/

def assertLtQ (x : Limb3) : Circuit Host Unit := do
  let _ ← Gadgets.toBits 254 (by decide) (constWire (q - 1) - pack3 x)

instance assertLtQCost (x : Limb3) : Cost.HasCost (assertLtQ x) ⟨254, 255⟩ := by
  unfold assertLtQ
  infer_instance

instance assertLtQMeta (x : Limb3) : Metadata.Facts (assertLtQ x) := by
  unfold assertLtQ
  infer_instance

theorem assertLtQ_checked {aff : Prop} (x : Limb3) (hx : aff → Limb3Affine x) :
    Shape.Checked aff (assertLtQ x) (fun _ => True) := by
  unfold assertLtQ
  apply Shape.Checked.bind (toBits_checked 254 (by decide) _ fun h =>
    (Affine.const _).sub (pack3_affine x (hx h)))
  intro _ _
  exact Shape.Checked.pure _ fun _ => trivial

theorem assertLtQ_safe {n : Nat} {x : Limb3} (hx : Limb3Reads n x) :
    Access.Safe n (assertLtQ x) (fun _ _ => True) := by
  unfold assertLtQ
  apply Access.Safe.bind (toBits_safe 254 (by decide)
    (Access.minus (Access.constReads n _) (pack3_reads hx)))
  intro _ _ _ _
  exact Access.Safe.pure _ fun _ _ => trivial

theorem assertLtQ_sound (env : Environment Host) (x : Limb3) (v : ℕ) (hx : Limb3At env x v) :
    soundJudge env (assertLtQ x) (fun _ => v < q) := by
  unfold assertLtQ
  apply soundJudge.bind (toBits_sound env 254 (by decide) _)
  intro _ ⟨hdiff, _⟩
  apply soundJudge.pure
  have hpack := pack3_eval_of_at env x v hx
  have hvlt : v < 2 ^ 254 := hx.2.2.2.1
  set d := ((constWire (q - 1) - pack3 x).eval env).val
  have hdeq : ((d : Host) + (v : Host)) = ((q - 1 : ℕ) : Host) := by
    have hd' : (d : Host) = (constWire (q - 1) - pack3 x).eval env := ZMod.natCast_zmod_val _
    rw [hd']
    simp only [constWire, circuit_norm, hpack]
    ring
  have hmod : (d + v) % scalarPrime = (q - 1) % scalarPrime := by
    have h1 := congrArg ZMod.val hdeq
    rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast] at h1
    exact h1
  have hq1 : q - 1 < scalarPrime := lt_trans (by decide : q - 1 < 2 ^ 254) width_lt
  rw [Nat.mod_eq_of_lt hq1] at hmod
  have hsum_lt : d + v < 2 ^ 255 := by
    have : d < 2 ^ 254 := hdiff
    omega
  have hp_gt : scalarPrime + (q - 1) > 2 ^ 255 := by decide
  have hdiv : d + v = q - 1 := by
    by_contra hne
    have hdv_lt_or_ge : d + v < q - 1 ∨ d + v ≥ q - 1 := Nat.lt_or_ge _ _
    rcases hdv_lt_or_ge with hlt | hge
    · have hlt' : d + v < scalarPrime := lt_trans hlt hq1
      rw [Nat.mod_eq_of_lt hlt'] at hmod
      omega
    · have hcast0 : ((d + v - (q - 1) : ℕ) : Host) = 0 := by
        rw [Nat.cast_sub hge, Nat.cast_add, hdeq, sub_self]
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (d + v - (q - 1)) scalarPrime).mp hcast0
      rcases m with _ | m
      · have hm0 : d + v - (q - 1) = 0 := by simpa using hm
        exact hne (by omega)
      · have hmul : d + v - (q - 1) ≥ scalarPrime := by rw [hm]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
  have hq0 : 0 < q := by decide
  omega

theorem assertLtQ_complete (env : ProverEnvironment Host) (x : Limb3) (v : ℕ)
    (hx : Limb3At env.toEnvironment x v) (hv : v < q) :
    completeJudge env (assertLtQ x) (fun _ => True) := by
  unfold assertLtQ
  have hpack := pack3_eval_of_at env.toEnvironment x v hx
  have hdiff_eq : (constWire (q - 1) - pack3 x).eval env.toEnvironment = ((q - 1 - v : ℕ) : Host) := by
    simp only [constWire, circuit_norm, hpack]
    have hle : v ≤ q - 1 := by omega
    rw [Nat.cast_sub hle]
  have hdiff_lt : ((constWire (q - 1) - pack3 x).eval env.toEnvironment).val < 2 ^ 254 := by
    rw [hdiff_eq, ZMod.val_natCast_of_lt (lt_trans (by omega) (by decide : q < scalarPrime))]
    have : q < 2 ^ 254 := q_lt
    omega
  apply completeJudge.bind (toBits_complete env 254 (by decide) _ hdiff_lt)
  intro _ _
  exact completeJudge.pure _ trivial

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
