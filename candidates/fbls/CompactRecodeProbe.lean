import Solution.BabyJubJubScalarMulFixedBaseBLS12381.CenterIR
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.RecodeCircuit
import Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13Base

namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13

open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Crt4Mont
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed12
open Witgen Solution.BabyJubJubScalarMulFixedBaseBLS12381.IRLimbs
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenNat
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.WitgenBigNat
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem compactTopMagnitude (k : Nat) :
    recode k / 2^250 % 2^3 = winMag k 239 15 / 2048 := by
  have hp : recPacked k 19 < 2^239 := recPacked_lt k 19
  change (2^239 * recDigit k 239 14 + recPacked k 19) / 2^250 % 2^3 = _
  unfold recDigit winMag winSign
  dsimp only
  split <;> omega

def packTop (n : Nat) : Nat := n % 2^250 + (n / 2^253) * 2^250
def expandTop (n : Nat) : Nat := n % 2^250 + (n / 2^250) * 2^253

theorem packTop_lt (n : Nat) (hn : n < 2^254) : packTop n < 2^251 := by
  unfold packTop
  have hm := Nat.mod_lt n (show 0 < 2^250 by decide)
  have hd : n / 2^253 < 2 := by omega
  omega

theorem expandTop_lt (n : Nat) (hn : n < 2^251) : expandTop n < 2^254 := by
  unfold expandTop
  have hm := Nat.mod_lt n (show 0 < 2^250 by decide)
  have hd : n / 2^250 < 2 := by omega
  omega

theorem expandTop_bit (n i : Nat) (hi : i < 254) :
    (expandTop n).testBit i =
      if i < 250 then n.testBit i else if i = 253 then n.testBit 250 else false := by
  have hm : n % 2^250 < 2^253 := lt_trans (Nat.mod_lt _ (by decide : 0 < 2^250)) (by decide)
  have he : expandTop n = 2^253 * (n / 2^250) + n % 2^250 := by
    simp only [expandTop]; omega
  rw [he, Nat.testBit_two_pow_mul_add _ hm]
  by_cases h : i < 250
  · rw [if_pos (show i < 253 by omega), if_pos h, Nat.testBit_mod_two_pow]
    simp [h]
  · by_cases h' : i = 253
    · subst i
      rw [if_neg (by decide), if_neg (by decide), if_pos rfl,
        Nat.testBit_div_two_pow]
    · have hi' : i < 253 := by omega
      rw [if_pos hi', if_neg h, if_neg h', Nat.testBit_mod_two_pow]
      simp [h]

theorem expand_packTop (n : Nat) (hn : n < 2^254)
    (hz : n / 2^250 % 8 = 0) : expandTop (packTop n) = n := by
  unfold expandTop packTop
  have hm := Nat.mod_lt n (show 0 < 2^250 by decide)
  have hdiv := Nat.mod_add_div n (2^250)
  have hdiv' := Nat.mod_add_div (n / 2^250) 8
  have he : n / 2^253 = n / 2^250 / 8 := by rw [Nat.div_div_eq_div_mul]; norm_num
  rw [he]
  omega

def smallExpr (x : Wire) : FExpr Host :=
  .add (packedExpr x 20) (.mul (.const (-(7 * 2^250 : Host))) (sliceExpr x 253 1))

def smallIR (x : Wire) : Witgen.WitgenIR Host 1 := .ir [] (.lit #v[smallExpr x])
def smallProgram (x : Wire) : M Host (VExpr Host 1) := Pure.pure (.lit #v[smallExpr x])
def smallValue (x : Wire) (env : ProverEnvironment Host) : Vector Host 1 :=
  #v[(recode (x.eval env.toEnvironment).val : Host) -
    (7 * 2^250 : Host) * (((x.eval env.toEnvironment).val / 2^253 % 2 : Nat) : Host)]

theorem smallExpr_eval (x : Wire) : EvalsF #[] (smallExpr x) (fun env =>
    (recode (x.eval env.toEnvironment).val : Host) -
      (7 * 2^250 : Host) * (((x.eval env.toEnvironment).val / 2^253 % 2 : Nat) : Host)) := by
  refine ((packedExpr_eval x 20).add ((EvalsF.const (-(7 * 2^250 : Host))).mul
    (sliceExpr_eval x 253 1))).congr fun env => ?_
  simp only [recode, pow_one]
  ring

theorem smallIR_eval (x : Wire) (env : ProverEnvironment Host) :
    (smallIR x).eval env = smallValue x env := by
  have hp : ComputesV #[] (smallProgram x) (smallValue x) := by
    refine Computes.pure (EvalsV.lit fun i hi => ?_)
    have hi0 : i = 0 := by omega
    subst hi0
    exact smallExpr_eval x
  have he : smallIR x = (smallProgram x).toIR := by rw [IRLimbs.toIR_eq]; rfl
  exact eval_ir_of_eq_toIR he hp env

def expandWires (bits : Vector Wire 251) : Vector Wire 254 :=
  Vector.ofFn fun i => if h : i.val < 250 then bits[i.val]'(by omega)
    else if i.val = 253 then bits[250] else constWire 0

theorem fieldBit (v : Host) (n i : Nat) (hi : i < n) :
    (Utils.Bits.fieldToBits n v)[i] = if v.val.testBit i then 1 else 0 := by
  rw [Utils.Bits.getElem_fieldToBits, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (v.val >>> i) with he | he <;> simp [he]

theorem expandWires_eval (env : Environment Host) (bits : Vector Wire 251) (v : Host)
    (hv : v.val < 2^251)
    (hb : bits.map (Expression.eval env) = Utils.Bits.fieldToBits 251 v) :
    (expandWires bits).map (Expression.eval env) =
      Utils.Bits.fieldToBits 254 (expandTop v.val : Host) := by
  have he : ((expandTop v.val : Nat) : Host).val = expandTop v.val :=
    ZMod.val_natCast_of_lt (lt_trans (expandTop_lt _ hv) (by decide : 2^254 < scalarPrime))
  ext i hi
  rw [Vector.getElem_map, fieldBit, he, expandTop_bit _ _ hi]
  by_cases h : i < 250
  · have hbi := congrArg (fun z : Vector Host 251 => z[i]'(by omega)) hb
    rw [Vector.getElem_map, fieldBit] at hbi
    simp only [expandWires, Vector.getElem_ofFn, h, ↓reduceDIte]
    simpa [h] using hbi
  · by_cases h' : i = 253
    · have hbi := congrArg (fun z : Vector Host 251 => z[250]) hb
      rw [Vector.getElem_map, fieldBit] at hbi
      simp only [expandWires, Vector.getElem_ofFn, h, ↓reduceDIte, h', ↓reduceIte]
      simpa [h, h'] using hbi
    · simp only [expandWires, Vector.getElem_ofFn, h, ↓reduceDIte, h', ↓reduceIte,
        constWire, Expression.eval]
      simp [h, h']

def smallSignedBits (k : Wire) : Circuit Host (Vector Wire 254) := do
  let w ← witnessIR (fields 1) (smallIR k)
  let compact ← compactBits 251 (by decide) w[0]
  let bits := expandWires compact
  let raw ← unpackAux bits 20
  raw === k
  return bits

instance smallIRCost (k : Wire) : Cost.HasCost (witnessIR (fields 1) (smallIR k)) ⟨1, 0⟩ :=
  ⟨CostIs.witnessIR (fields 1) (smallIR k)⟩

instance smallIRMeta (k : Wire) : Metadata.Facts (witnessIR (fields 1) (smallIR k)) := by
  constructor <;> intro n <;> simp only [circuit_norm, seval]

instance smallSignedBitsCost (k : Wire) : Cost.HasCost (smallSignedBits k) ⟨271, 272⟩ := by
  unfold smallSignedBits
  infer_instance

instance smallSignedBitsMeta (k : Wire) : Metadata.Facts (smallSignedBits k) := by
  unfold smallSignedBits
  infer_instance

theorem expandWires_affine {aff : Prop} (bits : Vector Wire 251)
    (hb : aff → ∀ i : Fin 251, Affine bits[i]) :
    aff → ∀ i : Fin 254, Affine (expandWires bits)[i] := by
  intro h i
  simp only [Fin.getElem_fin, expandWires, Vector.getElem_ofFn]
  split
  · exact hb h ⟨i.val, by omega⟩
  · split
    · exact hb h ⟨250, by decide⟩
    · exact Affine.const _

theorem expandWires_reads {n : Nat} (bits : Vector Wire 251)
    (hb : ∀ i : Fin 251, Access.Reads n bits[i]) :
    ∀ i : Fin 254, Access.Reads n (expandWires bits)[i] := by
  intro i
  simp only [Fin.getElem_fin, expandWires, Vector.getElem_ofFn]
  split
  · exact hb ⟨i.val, by omega⟩
  · split
    · exact hb ⟨250, by decide⟩
    · exact Access.constReads _ _

theorem smallSignedBits_checked {aff : Prop} (k : Wire) (hk : aff → Affine k) :
    Shape.Checked aff (smallSignedBits k) (fun v => ∀ i : Fin 254, Affine v[i]) := by
  have hw : Shape.Checked aff (witnessIR (fields 1) (smallIR k)) (fun w => Affine w[0]) :=
    ⟨fun _ => IsR1CSCirc.witnessIR _ _, UsesIRCirc.witnessIR _ _ (by trivial),
     fun n _ => Affine.var ⟨n⟩⟩
  unfold smallSignedBits
  apply Shape.Checked.bind hw; intro w hw
  apply Shape.Checked.bind (compactBits_checked 251 (by decide) w[0] hw); intro bits hbits
  have hx := expandWires_affine bits hbits
  apply Shape.Checked.bind (unpackAux_checked _ hx 20); intro raw hraw
  apply Shape.Checked.bind (Shape.eq_checked _ _ fun h => isR1CSRow_of_affine ((hraw h).sub (hk h)))
  intro _ _
  exact Shape.Checked.pure _ hx

theorem smallSignedBits_safe {n : Nat} {k : Wire} (hk : Access.Reads n k) :
    Access.Safe n (smallSignedBits k) (fun m v => ∀ i : Fin 254, Access.Reads m v[i]) := by
  have hw : Access.Safe n (witnessIR (fields 1) (smallIR k)) (fun m w => Access.Reads m w[0]) := by
    intro m hm
    constructor
    · intro e e'
      refine ⟨?_, trivial⟩
      intro he
      rw [smallIR_eval, smallIR_eval]
      unfold smallValue
      have hk' : k.eval e.toEnvironment = k.eval e'.toEnvironment := Access.readsLater hk hm e e' he
      exact congrArg (fun v : Host => #v[(recode v.val : Host) -
        (7 * 2^250 : Host) * (((v.val / 2^253 % 2 : Nat) : Host))]) hk'
    · intro e e' he
      change Expression.eval e.toEnvironment (var ⟨m⟩ : Wire) = Expression.eval e'.toEnvironment (var ⟨m⟩ : Wire)
      apply he; change m < m + 1; omega
  unfold smallSignedBits
  apply Access.Safe.bind hw; intro m _ w hw
  apply Access.Safe.bind (compactBits_safe 251 (by decide) hw); intro m' _ bits hb
  have hx := expandWires_reads bits hb
  apply Access.Safe.bind (unpackAux_safe hx 20); intro j hj raw _
  apply Access.Safe.bind (Access.equalitySafe _ _); intro l hl _ _
  exact Access.Safe.pure _ fun _ ht i => Access.readsLater (hx i) (hj.trans (hl.trans ht))

theorem smallSignedBits_sound (env : Environment Host) (k : Wire) :
    soundJudge env (smallSignedBits k) (fun bits => (k.eval env).val < 2^254 ∧
      winMag (k.eval env).val 239 15 < 2048 ∧
      ∀ i : Fin 254, bits[i].eval env = if (recode (k.eval env).val).testBit i.val then 1 else 0) := by
  have hw : soundJudge env (witnessIR (fields 1) (smallIR k)) (fun _ => True) := by
    intro n _; trivial
  unfold smallSignedBits
  apply soundJudge.bind hw; intro w _
  apply soundJudge.bind (compactBits_sound env 251 (by decide) w[0]); intro bits ⟨hwlt, hbits⟩
  let v : Host := expandTop (w[0].eval env).val
  have hve : v.val = expandTop (w[0].eval env).val :=
    ZMod.val_natCast_of_lt (lt_trans (expandTop_lt _ hwlt) (by decide : 2^254 < scalarPrime))
  have hvlt : v.val < 2^254 := by rw [hve]; exact expandTop_lt _ hwlt
  have hb := expandWires_eval env bits _ hwlt hbits
  apply soundJudge.bind (unpackAux_sound env _ v hvlt hb 20 (by decide)); intro raw hraw
  apply soundJudge.bind (eq_sound env _ _); intro _ heq
  apply soundJudge.pure
  have hkv : (k.eval env).val = recode v.val := by
    rw [← heq, hraw]
    exact ZMod.val_natCast_of_lt (lt_trans (recode_lt _) (by decide : 2^254 < scalarPrime))
  have hbb : ∀ i : Fin 254, (expandWires bits)[i].eval env =
      if v.val.testBit i.val then 1 else 0 := by
    intro i
    have hi := congrArg (fun u : Vector Host 254 => u[i.val]) hb
    rw [Vector.getElem_map, fieldBit] at hi
    exact hi
  refine ⟨by rw [hkv]; exact recode_lt _, ?_, ?_⟩
  · have hz : v.val / 2^250 % 8 = 0 := by
      rw [hve]
      unfold expandTop
      have hm := Nat.mod_lt (w[0].eval env).val (show 0 < 2^250 by decide)
      omega
    have hs := compactTopMagnitude (recode v.val)
    rw [recode_twice _ hvlt] at hs
    rw [hkv]
    omega
  · rw [hkv, recode_twice _ hvlt]
    exact hbb

theorem pack_recode_value (k : Nat) (hk : k < 2^254)
    (hm : winMag k 239 15 < 2048) :
    (packTop (recode k) : Host) = (recode k : Host) -
      (7 * 2^250 : Host) * (((k / 2^253 % 2 : Nat) : Host)) := by
  have hz : recode k / 2^250 % 8 = 0 := by
    change recode _ / 2^250 % 2^3 = 0
    rw [compactTopMagnitude, Nat.div_eq_of_lt hm]
  have hs := recode_sign k 19 (by decide)
  have hs' : (recode k).testBit 253 = k.testBit 253 := by
    simpa [winOff, winWid] using hs
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hs'
  have hmod1 := Nat.mod_lt (recode k / 2^253) (by decide : 0 < 2)
  have hmod2 := Nat.mod_lt (k / 2^253) (by decide : 0 < 2)
  simp only [decide_eq_decide] at hs'
  have heq : recode k / 2^253 % 2 = k / 2^253 % 2 := by omega
  have hdiv : recode k / 2^253 < 2 := by have hh := recode_lt k; omega
  have hn : packTop (recode k) + 7*2^250*(k / 2^253 % 2) = recode k := by
    unfold packTop
    have h1 := Nat.mod_add_div (recode k) (2^250)
    have h2 := Nat.mod_add_div (recode k / 2^250) 8
    have hd : recode k / 2^253 = recode k / 2^250 / 8 := by
      rw [Nat.div_div_eq_div_mul]; norm_num
    omega
  have hf := congrArg (fun n : Nat => (n : Host)) hn
  push_cast at hf
  linear_combination hf

theorem smallSignedBits_complete (env : ProverEnvironment Host) (k : Wire)
    (hk : (k.eval env.toEnvironment).val < 2^254)
    (hm : winMag (k.eval env.toEnvironment).val 239 15 < 2048) :
    completeJudge env (smallSignedBits k) (fun bits => ∀ i : Fin 254,
      bits[i].eval env.toEnvironment = if (recode (k.eval env.toEnvironment).val).testBit i.val then 1 else 0) := by
  have hw : completeJudge env (witnessIR (fields 1) (smallIR k))
      (fun w => ∀ i : Fin 1, w[i].eval env.toEnvironment = ((smallIR k).eval env)[i]) := by
    intro n h; simp only [circuit_norm] at h ⊢; exact h
  unfold smallSignedBits
  apply completeJudge.bind hw; intro w hw
  have ha : (w[0].eval env.toEnvironment).val = packTop (recode (k.eval env.toEnvironment).val) := by
    have hv := hw ⟨0, by decide⟩
    rw [smallIR_eval] at hv
    dsimp [smallValue] at hv
    have hp := pack_recode_value (k.eval env.toEnvironment).val hk hm
    norm_num only [Nat.reducePow] at hv hp
    rw [← hp] at hv
    rw [hv, ZMod.val_natCast_of_lt (lt_trans (packTop_lt _ (recode_lt _)) (by decide : 2^251 < scalarPrime))]
  have hwlt : (w[0].eval env.toEnvironment).val < 2^251 := by rw [ha]; exact packTop_lt _ (recode_lt _)
  apply completeJudge.bind (compactBits_complete env 251 (by decide) w[0] hwlt); intro bits hbits
  let v : Host := expandTop (w[0].eval env.toEnvironment).val
  have hz : recode (k.eval env.toEnvironment).val / 2^250 % 8 = 0 := by
    change recode _ / 2^250 % 2^3 = 0
    rw [compactTopMagnitude, Nat.div_eq_of_lt hm]
  have hve : v.val = recode (k.eval env.toEnvironment).val := by
    dsimp [v]
    rw [ZMod.val_natCast_of_lt (lt_trans (expandTop_lt _ hwlt) (by decide : 2^254 < scalarPrime)), ha]
    exact expand_packTop _ (recode_lt _) hz
  have hvlt : v.val < 2^254 := by rw [hve]; exact recode_lt _
  have hb := expandWires_eval env.toEnvironment bits _ hwlt hbits
  apply completeJudge.bind (unpackAux_complete env (expandWires bits) v hvlt hb 20 (by decide)); intro raw hraw
  apply completeJudge.bind (eq_complete env _ _ (by
    rw [hraw]; change ((recode v.val):Host) = _
    rw [hve, recode_twice _ hk, ZMod.natCast_zmod_val]))
  intro _ _
  apply completeJudge.pure
  intro i
  have hi := congrArg (fun u : Vector Host 254 => u[i.val]) hb
  rw [Vector.getElem_map, fieldBit] at hi
  rw [← hve]
  exact hi

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.Windowed13
