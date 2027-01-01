import Solution.BabyJubJubScalarMulFixedBaseBLS12381.CompactRecodeProbe
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.CenterIR
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.RecodeCircuit
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13Base

/-! Center each scalar by adding a bounded multiple of the subgroup order.
Range checks and a three-bit zero check suffice. The verifier never needs
to recompute the prover's approximate quotient. -/
set_option maxRecDepth 4096

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13

open Specs.BLS12381Fr
open Specs.BabyJubJub (base8)
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.GroupLaw
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.MontCurve
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Table11 (base8_inSubgroup)
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed12

set_option maxHeartbeats 600000

theorem center_mag (k : Nat) (hk : k < 2^254) : winMag (center k) 239 15 < 2048 := by
  obtain ⟨-, -, h1, h2⟩ := center_bounds k hk
  unfold winMag winSign
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  split <;> omega

theorem topMagnitude (k : Nat) :
    recode k / 2^250 % 2^3 = winMag k 239 15 / 2048 := by
  have hp : recPacked k 19 < 2^239 := recPacked_lt k 19
  change (2^239 * recDigit k 239 14 + recPacked k 19) / 2^250 % 2^3 = _
  unfold recDigit winMag winSign
  dsimp only
  split <;> omega

theorem topMagnitude_eval (env : Environment Host) (bits : Vector Wire 254) (k : Nat)
    (hbits : ∀ i : Fin 254, bits[i].eval env = if (recode k).testBit i.val then 1 else 0) :
    ((bitsSum bits 250 3).eval env).val = winMag k 239 15 / 2048 := by
  let v : Host := recode k
  have hv : v.val = recode k :=
    ZMod.val_natCast_of_lt (lt_trans (recode_lt _) (by decide : 2^254 < scalarPrime))
  have hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 254 v := by
    ext i hi
    have h := hbits ⟨i, hi⟩
    simp only [Fin.getElem_fin] at h
    rw [Vector.getElem_map, h, Utils.Bits.getElem_fieldToBits, hv]
    rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (recode k >>> i) with he | he <;> simp [he]
  have ht := (bitsSum_eval env bits v (by rw [hv]; exact recode_lt _) hb 250 3 (by decide) (by decide)).1
  rw [ht, hv, topMagnitude]

def centerWire (k t : Wire) : Wire := k + constWire (7 * l_order) - constWire l_order * t

theorem centerWire_congr (env : Environment Host) (k t : Wire) :
    (((centerWire k t).eval env).val + (t.eval env).val * l_order) % scalarPrime =
      ((k.eval env).val + 7 * l_order) % scalarPrime := by
  have he : ((((centerWire k t).eval env).val + (t.eval env).val * l_order : Nat) : Host) =
      (((k.eval env).val + 7 * l_order : Nat) : Host) := by
    simp only [centerWire, eval_sub, Expression.eval, constWire]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  simpa only [ZMod.val_natCast] using congrArg ZMod.val he

theorem centerWire_eq (env : Environment Host) (k t : Wire)
    (hk : (k.eval env).val < 2^254) (ht : (t.eval env).val < 2^4)
    (hc : ((centerWire k t).eval env).val < 2^254) :
    ((centerWire k t).eval env).val + (t.eval env).val * l_order = (k.eval env).val + 7 * l_order := by
  have he := centerWire_congr env k t
  unfold scalarPrime l_order at *
  omega

theorem centerWire_eval (env : Environment Host) (k t : Wire)
    (hk : (k.eval env).val < 2^254) (ht : (t.eval env).val = quotient (k.eval env).val) :
    ((centerWire k t).eval env).val = center (k.eval env).val := by
  have he := centerWire_congr env k t
  have hlt := ZMod.val_lt ((centerWire k t).eval env)
  obtain ⟨h1, h2, h3, h4⟩ := center_bounds _ hk
  rw [ht] at he
  unfold scalarPrime l_order at *
  omega

theorem orderShift (v t : Nat) : smul (v + t * l_order) base8 = smul v base8 := by
  have hz : smul t Specs.BabyJubJub.zero = Specs.BabyJubJub.zero := by
    induction t with | zero => rfl | succ m ih => simp [smul, ih, GroupLaw.add_zero]
  rw [smul_add base8_inSubgroup.1, smul_mul base8_inSubgroup.1, base8_inSubgroup.2, hz,
      GroupLaw.add_zero]

attribute [local irreducible] smallSignedBits

def centeredBits (k : Wire) : Circuit Host (Vector Wire 254) := do
  let t ← witnessIR (fields 1) (quotientIR k)
  let _ ← compactBits 4 (by decide) t[0]
  let bits ← smallSignedBits (centerWire k t[0])
  return bits

instance quotientIRCost (k : Wire) : Cost.HasCost (witnessIR (fields 1) (quotientIR k)) ⟨1, 0⟩ :=
  ⟨CostIs.witnessIR (fields 1) (quotientIR k)⟩

instance quotientIRMeta (k : Wire) : Metadata.Facts (witnessIR (fields 1) (quotientIR k)) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance centeredBitsCost (k : Wire) : Cost.HasCost (centeredBits k) ⟨275, 276⟩ := by
  unfold centeredBits
  infer_instance

instance centeredBitsMeta (k : Wire) : Metadata.Facts (centeredBits k) := by
  unfold centeredBits
  infer_instance

theorem centeredBits_checked {aff : Prop} (k : Wire) (hk : aff → Affine k) :
    Shape.Checked aff (centeredBits k) (fun v => ∀ i : Fin 254, Affine v[i]) := by
  have hw : Shape.Checked aff (witnessIR (fields 1) (quotientIR k)) (fun w => Affine w[0]) :=
    ⟨fun _ => IsR1CSCirc.witnessIR _ _, UsesIRCirc.witnessIR _ _ (isIR_quotientIR k),
     fun n _ => Affine.var ⟨n⟩⟩
  unfold centeredBits
  apply Shape.Checked.bind hw; intro w hw
  apply Shape.Checked.bind (compactBits_checked 4 (by decide) w[0] hw); intro _ _
  exact smallSignedBits_checked _ (fun h =>
    ((hk h).add (Affine.const _)).sub ((hw h).fconst_mul _))

theorem centeredBits_safe {n : Nat} {k : Wire} (hk : Access.Reads n k) :
    Access.Safe n (centeredBits k) (fun m v => ∀ i : Fin 254, Access.Reads m v[i]) := by
  have hw : Access.Safe n (witnessIR (fields 1) (quotientIR k)) (fun m w => Access.Reads m w[0]) := by
    intro m hm
    constructor
    · intro e e'
      refine ⟨?_, trivial⟩
      intro he
      rw [quotientIR_eval, quotientIR_eval]
      unfold quotientValue
      have hk' : k.eval e.toEnvironment = k.eval e'.toEnvironment := Access.readsLater hk hm e e' he
      exact congrArg (fun v : Host => #v[(quotient v.val : Host)]) hk'
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨m⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨m⟩ : Wire)
      apply he; change m < m + 1; omega
  unfold centeredBits
  apply Access.Safe.bind hw; intro m hm w hw
  apply Access.Safe.bind (compactBits_safe 4 (by decide) hw); intro m' hm' _ _
  have hc : Access.Reads m' (centerWire k w[0]) :=
    Access.minus (Access.plus (Access.readsLater hk (hm.trans hm')) (Access.constReads _ _))
      (Access.times (Access.constReads _ _) (Access.readsLater hw hm'))
  exact smallSignedBits_safe hc

theorem centeredBits_sound (env : Environment Host) (k : Wire) (hk : (k.eval env).val < 2^254) :
    soundJudge env (centeredBits k) (fun bits => ∃ kv, kv < 2^254 ∧
      smul (k.eval env).val base8 = smul kv base8 ∧ winMag kv 239 15 < 2048 ∧
      ∀ i : Fin 254, bits[i].eval env = if (recode kv).testBit i.val then 1 else 0) := by
  have hw : soundJudge env (witnessIR (fields 1) (quotientIR k)) (fun _ => True) := by
    intro n _; trivial
  unfold centeredBits
  apply soundJudge.bind hw; intro w _
  apply soundJudge.bind (compactBits_sound env 4 (by decide) w[0]); intro _ ⟨ht, _⟩
  apply soundJudge.weaken (smallSignedBits_sound env (centerWire k w[0])); intro bits ⟨hlt, hmag, hb⟩
  refine ⟨_, hlt, ?_, hmag, hb⟩
  rw [← orderShift _ 7, ← centerWire_eq env k w[0] hk ht hlt, orderShift]

theorem centeredBits_complete (env : ProverEnvironment Host) (k : Wire)
    (hk : (k.eval env.toEnvironment).val < 2^254) :
    completeJudge env (centeredBits k) (fun bits => ∃ kv, kv < 2^254 ∧ winMag kv 239 15 < 2048 ∧
      ∀ i : Fin 254, bits[i].eval env.toEnvironment = if (recode kv).testBit i.val then 1 else 0) := by
  have hw : completeJudge env (witnessIR (fields 1) (quotientIR k))
      (fun w => ∀ i : Fin 1, w[i].eval env.toEnvironment = ((quotientIR k).eval env)[i]) := by
    intro n h; simp only [circuit_norm] at h ⊢; exact h
  unfold centeredBits
  apply completeJudge.bind hw; intro w hw
  have ht : (w[0].eval env.toEnvironment).val = quotient (k.eval env.toEnvironment).val := by
    have hv := hw ⟨0, by decide⟩
    rw [quotientIR_eval] at hv
    change w[0].eval env.toEnvironment = ((quotient (k.eval env.toEnvironment).val):Host) at hv
    rw [hv, ZMod.val_natCast_of_lt (lt_trans (center_bounds _ hk).1 (by decide : 2^4 < scalarPrime))]
  have hwlt : (w[0].eval env.toEnvironment).val < 2^4 := by rw [ht]; exact (center_bounds _ hk).1
  apply completeJudge.bind (compactBits_complete env 4 (by decide) w[0] hwlt); intro _ _
  have hc := centerWire_eval env.toEnvironment k w[0] hk ht
  have hclt : ((centerWire k w[0]).eval env.toEnvironment).val < 2^254 := by
    rw [hc]; exact lt_trans (center_bounds _ hk).2.2.2 (by decide)
  have hmag : winMag ((centerWire k w[0]).eval env.toEnvironment).val 239 15 < 2048 := by
    rw [hc]; exact center_mag _ hk
  apply completeJudge.weaken (smallSignedBits_complete env _ hclt hmag); intro bits hb
  exact ⟨_, hclt, hmag, hb⟩

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
