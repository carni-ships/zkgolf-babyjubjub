import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.RecodeIR

/-! The single packed witness is decomposed into bits once. Each signed
window checks its preimage with a single multiplication by the sign.
The first eleven bits pass through unchanged. -/
namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13

open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont

set_option maxHeartbeats 600000

def unpackAux (bits : Vector Wire 254) : Nat → Circuit Host Wire
  | 0 => pure (bitsSum bits 0 11)
  | m + 1 => do
    let prev ← unpackAux bits m
    let off := winOff m
    let n := winWid m - 1
    let low := bitsSum bits off n
    let prod ← mulWire (bitsSum bits (off + n) 1) (constWire 2 * low + constWire 1)
    return constWire (2 ^ off) * (constWire (2 ^ n) - constWire 1 - low + prod) + prev

instance unpackAuxCost (bits : Vector Wire 254) (m : Nat) :
    Cost.HasCost (unpackAux bits m) ⟨m, m⟩ := by
  induction m with
  | zero => unfold unpackAux; infer_instance
  | succ m ih =>
    unfold unpackAux
    exact ⟨CostIs.bind ih.count fun _ => CostIs.bind (mulWireCost _ _).count fun _ => CostIs.pure _⟩

instance unpackAuxMeta (bits : Vector Wire 254) (m : Nat) :
    Metadata.Facts (unpackAux bits m) := by
  induction m with
  | zero => unfold unpackAux; infer_instance
  | succ m ih => unfold unpackAux; infer_instance

theorem unpackAux_checked {aff : Prop} (bits : Vector Wire 254)
    (hb : aff → ∀ i : Fin 254, Affine bits[i]) (m : Nat) :
    Shape.Checked aff (unpackAux bits m) Affine := by
  induction m with
  | zero => unfold unpackAux; exact Shape.Checked.pure _ fun h => bitsSum_affine _ _ _ (hb h)
  | succ m ih =>
    unfold unpackAux
    apply Shape.Checked.bind ih; intro prev hprev
    apply Shape.Checked.bind (mulWire_checked _ _ (fun h => bitsSum_affine _ _ _ (hb h))
      (fun h => Affine.add ((bitsSum_affine _ _ _ (hb h)).fconst_mul _) (Affine.const _)))
    intro prod hp
    exact Shape.Checked.pure _ fun h =>
      Affine.add ((((Affine.sub (Affine.const _) (Affine.const _)).sub
        (bitsSum_affine _ _ _ (hb h))).add (hp h)).fconst_mul _) (hprev h)

theorem unpackAux_safe {n : Nat} {bits : Vector Wire 254}
    (hb : ∀ i : Fin 254, Access.Reads n bits[i]) (m : Nat) :
    Access.Safe n (unpackAux bits m) Access.Reads := by
  induction m with
  | zero => unfold unpackAux; exact Access.Safe.pure _ fun _ h => Access.readsLater (bitsSum_reads _ _ _ hb) h
  | succ m ih =>
    unfold unpackAux
    apply Access.Safe.bind ih; intro k hk prev hprev
    have hb' := fun i => Access.readsLater (hb i) hk
    apply Access.Safe.bind (mulWire_safe (bitsSum_reads _ _ _ hb')
      (Access.plus (Access.times (Access.constReads k _) (bitsSum_reads _ _ _ hb')) (Access.constReads k _)))
    intro k' hk' prod hp
    refine Access.Safe.pure _ fun j hj => ?_
    have hbj := fun i => Access.readsLater (hb' i) (hk'.trans hj)
    exact Access.plus
      (Access.times (Access.constReads j _)
        (Access.plus (Access.minus (Access.minus (Access.constReads j _) (Access.constReads j _))
          (bitsSum_reads _ _ _ hbj)) (Access.readsLater hp hj)))
      (Access.readsLater hprev (hk'.trans hj))

private theorem unpackStep (env : Environment Host) (bits : Vector Wire 254) (v : Host)
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v)
    (m : Nat) (hm : m < 20) (prev prod : Wire)
    (hprev : prev.eval env = (recPacked v.val m : Host))
    (hp : prod.eval env = (bitsSum bits (winOff m + (winWid m - 1)) 1).eval env *
      (constWire 2 * bitsSum bits (winOff m) (winWid m - 1) + constWire 1).eval env) :
    (constWire (2 ^ winOff m) * (constWire (2 ^ (winWid m - 1)) - constWire 1 -
      bitsSum bits (winOff m) (winWid m - 1) + prod) + prev).eval env =
      (recPacked v.val (m + 1) : Host) := by
  have hw := winOff_lt_254 m hm
  have hpow : 2 ^ (winWid m - 1) < scalarPrime :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : winWid m - 1 ≤ 254)) (by decide)
  have hlow := (bitsSum_eval env bits v hv hb (winOff m) (winWid m - 1) (by omega) hpow).2
  have hsign := (bitsSum_eval env bits v hv hb (winOff m + (winWid m - 1)) 1 (by omega) (by decide)).2
  simp only [eval_sub, Expression.eval, constWire, hprev, hp, hlow, hsign, recPacked]
  push_cast
  rw [← recDigit_cast]
  ring

theorem unpackAux_sound (env : Environment Host) (bits : Vector Wire 254) (v : Host)
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v)
    (m : Nat) (hm : m ≤ 20) :
    soundJudge env (unpackAux bits m) (fun y => y.eval env = (recPacked v.val m : Host)) := by
  induction m with
  | zero =>
    unfold unpackAux
    apply soundJudge.pure
    simpa only [recPacked, pow_zero, Nat.div_one] using
      (bitsSum_eval env bits v hv hb 0 11 (by decide) (by decide)).2
  | succ m ih =>
    unfold unpackAux
    apply soundJudge.bind (ih (by omega)); intro prev hprev
    apply soundJudge.bind (mulWire_sound env _ _); intro prod hp
    exact soundJudge.pure _ (unpackStep env bits v hv hb m hm prev prod hprev hp)

theorem unpackAux_complete (env : ProverEnvironment Host) (bits : Vector Wire 254) (v : Host)
    (hv : v.val < 2 ^ 254) (hb : bits.map (Expression.eval env.toEnvironment) = Utils.Bits.fieldToBits 254 v)
    (m : Nat) (hm : m ≤ 20) :
    completeJudge env (unpackAux bits m) (fun y => y.eval env.toEnvironment = (recPacked v.val m : Host)) := by
  induction m with
  | zero =>
    unfold unpackAux
    apply completeJudge.pure
    simpa only [recPacked, pow_zero, Nat.div_one] using
      (bitsSum_eval env.toEnvironment bits v hv hb 0 11 (by decide) (by decide)).2
  | succ m ih =>
    unfold unpackAux
    apply completeJudge.bind (ih (by omega)); intro prev hprev
    apply completeJudge.bind (mulWire_complete env _ _); intro prod hp
    exact completeJudge.pure _ (unpackStep env.toEnvironment bits v hv hb m hm prev prod hprev hp)

def signedBits (k : Wire) : Circuit Host (Vector Wire 254) := do
  let w ← witnessIR (fields 1) (recIR k)
  let bits ← compactBits 254 (by decide) w[0]
  let raw ← unpackAux bits 20
  raw === k
  return bits

instance recIRCost (k : Wire) : Cost.HasCost (witnessIR (fields 1) (recIR k)) ⟨1, 0⟩ :=
  ⟨CostIs.witnessIR (fields 1) (recIR k)⟩

instance recIRMeta (k : Wire) : Metadata.Facts (witnessIR (fields 1) (recIR k)) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance signedBitsCost (k : Wire) : Cost.HasCost (signedBits k) ⟨274, 275⟩ := by
  unfold signedBits
  infer_instance

instance signedBitsMeta (k : Wire) : Metadata.Facts (signedBits k) := by
  unfold signedBits
  infer_instance

theorem signedBits_checked {aff : Prop} (k : Wire) (hk : aff → Affine k) :
    Shape.Checked aff (signedBits k) (fun v => ∀ i : Fin 254, Affine v[i]) := by
  have hw : Shape.Checked aff (witnessIR (fields 1) (recIR k)) (fun w => Affine w[0]) :=
    ⟨fun _ => IsR1CSCirc.witnessIR _ _, UsesIRCirc.witnessIR _ _ (isIR_recIR k),
     fun n _ => Affine.var ⟨n⟩⟩
  unfold signedBits
  apply Shape.Checked.bind hw; intro w hw
  apply Shape.Checked.bind (compactBits_checked 254 (by decide) w[0] hw); intro bits hbits
  apply Shape.Checked.bind (unpackAux_checked bits hbits 20); intro raw hraw
  apply Shape.Checked.bind (Shape.eq_checked _ _ fun h => isR1CSRow_of_affine ((hraw h).sub (hk h)))
  intro _ _
  exact Shape.Checked.pure _ hbits

theorem signedBits_safe {n : Nat} {k : Wire} (hk : Access.Reads n k) :
    Access.Safe n (signedBits k) (fun m v => ∀ i : Fin 254, Access.Reads m v[i]) := by
  have hw : Access.Safe n (witnessIR (fields 1) (recIR k)) (fun m w => Access.Reads m w[0]) := by
    intro m hm
    constructor
    · intro e e'
      refine ⟨?_, trivial⟩
      intro he
      rw [recIR_eval, recIR_eval]
      unfold recValue
      have hk' : k.eval e.toEnvironment = k.eval e'.toEnvironment := Access.readsLater hk hm e e' he
      exact congrArg (fun v : Host => #v[(recode v.val : Host)]) hk'
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨m⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨m⟩ : Wire)
      apply he; change m < m + 1; omega
  unfold signedBits
  apply Access.Safe.bind hw; intro m _ w hw
  apply Access.Safe.bind (compactBits_safe 254 (by decide) hw); intro m' _ bits hb
  apply Access.Safe.bind (unpackAux_safe hb 20); intro j hj raw _
  apply Access.Safe.bind (Access.equalitySafe _ _); intro l hl _ _
  exact Access.Safe.pure _ fun _ ht i => Access.readsLater (hb i) (hj.trans (hl.trans ht))

private theorem fieldToBits_eval {m : Nat} (env : Environment Host) (bits : Vector Wire m) (v : Host)
    (h : Vector.map (Expression.eval env) bits = Utils.Bits.fieldToBits m v) :
    ∀ i : Fin m, bits[i].eval env = if v.val.testBit i.val then 1 else 0 := by
  intro i
  have hi := congrArg (fun u => u[i.val]) h
  simp only [Vector.getElem_map] at hi
  rw [Fin.getElem_fin, hi, Utils.Bits.getElem_fieldToBits]
  rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  have hlt := Nat.mod_lt (v.val >>> i.val) (by decide : 0 < 2)
  rcases (show v.val >>> i.val % 2 = 0 ∨ v.val >>> i.val % 2 = 1 by omega) with h | h <;> simp [h]

theorem signedBits_sound (env : Environment Host) (k : Wire) :
    soundJudge env (signedBits k) (fun bits => (k.eval env).val < 2^254 ∧
      ∀ i : Fin 254, bits[i].eval env = if (recode (k.eval env).val).testBit i.val then 1 else 0) := by
  have hw : soundJudge env (witnessIR (fields 1) (recIR k)) (fun _ => True) := by
    intro n _; trivial
  unfold signedBits
  apply soundJudge.bind hw; intro w _
  apply soundJudge.bind (compactBits_sound env 254 (by decide) w[0]); intro bits ⟨hwlt, hbits⟩
  apply soundJudge.bind (unpackAux_sound env bits _ hwlt hbits 20 (by decide)); intro raw hraw
  apply soundJudge.bind (eq_sound env _ _); intro _ heq
  apply soundJudge.pure
  have hkv : (k.eval env).val = recode (w[0].eval env).val := by
    rw [← heq, hraw]
    exact ZMod.val_natCast_of_lt (lt_trans (recode_lt _) (by decide : 2^254 < scalarPrime))
  rw [hkv, recode_twice _ hwlt]
  exact ⟨recode_lt _, fieldToBits_eval env bits _ hbits⟩

theorem signedBits_complete (env : ProverEnvironment Host) (k : Wire)
    (hk : (k.eval env.toEnvironment).val < 2^254) :
    completeJudge env (signedBits k) (fun bits => ∀ i : Fin 254,
      bits[i].eval env.toEnvironment = if (recode (k.eval env.toEnvironment).val).testBit i.val then 1 else 0) := by
  have hw : completeJudge env (witnessIR (fields 1) (recIR k))
      (fun w => ∀ i : Fin 1, w[i].eval env.toEnvironment = ((recIR k).eval env)[i]) := by
    intro n h; simp only [circuit_norm] at h ⊢; exact h
  unfold signedBits
  apply completeJudge.bind hw; intro w hw
  have ha : (w[0].eval env.toEnvironment).val = recode (k.eval env.toEnvironment).val := by
    have hv := hw ⟨0, by decide⟩
    rw [recIR_eval] at hv
    change w[0].eval env.toEnvironment = ((recode (k.eval env.toEnvironment).val):Host) at hv
    rw [hv, ZMod.val_natCast_of_lt (lt_trans (recode_lt _) (by decide : 2^254 < scalarPrime))]
  have hwlt : (w[0].eval env.toEnvironment).val < 2^254 := by rw [ha]; exact recode_lt _
  apply completeJudge.bind (compactBits_complete env 254 (by decide) w[0] hwlt); intro bits hbits
  apply completeJudge.bind (unpackAux_complete env bits _ hwlt hbits 20 (by decide)); intro raw hraw
  apply completeJudge.bind (eq_complete env _ _ (by
    rw [hraw]; change ((recode (w[0].eval env.toEnvironment).val):Host) = _
    rw [ha, recode_twice _ hk, ZMod.natCast_zmod_val]))
  intro _ _
  apply completeJudge.pure
  rw [← ha]
  exact fieldToBits_eval env.toEnvironment bits _ hbits

/-! Magnitudes are already available in the recoded bit vector. -/
def directBits (_s : Wire) (f : Nat → Wire) (k : Nat) : Circuit Host (Vector Wire k) :=
  pure (Vector.ofFn fun i => f i.val)

instance directBitsCost (s : Wire) (f : Nat → Wire) (k : Nat) :
    Cost.HasCost (directBits s f k) ⟨0, 0⟩ := by
  unfold directBits; infer_instance

instance directBitsMeta (s : Wire) (f : Nat → Wire) (k : Nat) :
    Metadata.Facts (directBits s f k) := by
  unfold directBits; infer_instance

theorem directBits_checked {aff : Prop} (s : Wire) (f : Nat → Wire) (k : Nat)
    (_hs : aff → Affine s) (hf : ∀ i < k, aff → Affine (f i)) :
    Shape.Checked aff (directBits s f k) (fun res => ∀ c : Fin k, Affine res[c]) := by
  apply Shape.Checked.pure; intro h c
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact hf c.val c.isLt h

theorem directBits_safe {n : Nat} (s : Wire) (f : Nat → Wire) (k : Nat)
    (_hs : Access.Reads n s) (hf : ∀ i < k, Access.Reads n (f i)) :
    Access.Safe n (directBits s f k) (fun t res => ∀ c : Fin k, Access.Reads t res[c]) := by
  apply Access.Safe.pure; intro j hj c
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact Access.readsLater (hf c.val c.isLt) hj

theorem directBits_sound (env : Environment Host) (s : Wire) (f : Nat → Wire) (k : Nat)
    (σ : Bool) (β : Nat → Bool)
    (_hs : s.eval env = if σ then 1 else 0)
    (hf : ∀ i < k, (f i).eval env = if xor (β i) (!σ) then 1 else 0) :
    soundJudge env (directBits s f k) (fun res =>
      ∀ c : Fin k, res[c].eval env = if xor (β c.val) (!σ) then 1 else 0) := by
  apply soundJudge.pure; intro c
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact hf c.val c.isLt

theorem directBits_complete (env : ProverEnvironment Host) (s : Wire) (f : Nat → Wire) (k : Nat)
    (σ : Bool) (β : Nat → Bool)
    (_hs : s.eval env.toEnvironment = if σ then 1 else 0)
    (hf : ∀ i < k, (f i).eval env.toEnvironment = if xor (β i) (!σ) then 1 else 0) :
    completeJudge env (directBits s f k) (fun res =>
      ∀ c : Fin k, res[c].eval env.toEnvironment = if xor (β c.val) (!σ) then 1 else 0) := by
  apply completeJudge.pure; intro c
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact hf c.val c.isLt

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
