import Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore

/-! A width-m bit decomposition needs only m - 1 new cells.  The remaining
bit is the scaled affine residual.  Checking its booleanity enforces the
missing high digit and eliminates the separate reconstruction constraint. -/
namespace Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore

open Specs.BLS12381Fr
open Challenge.CostR1CS Challenge.WitgenIR
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.Baseline
open Solution.BabyJubJubScalarMulFixedBaseBLS12381.BigIntShape
open Utils.Bits

private def fullBits {n : ℕ} (x : Wire) (bits : Vector Wire n) : Vector Wire (n+1) :=
  bits.push ((x - fieldFromBitsExpr bits) * ((2 ^ n : Host)⁻¹))

private def shortBits (n : ℕ) (x : Wire) : Circuit Host (Vector Wire (n+1)) := do
  let bits ← witnessVector n (x.bits n)
  let all := fullBits x bits
  Circuit.forEach all (fun a => assertZero (a * (a - 1)))
  return all

private theorem packPush {n : ℕ} (b : Vector Host n) (a : Host) :
    fieldFromBits (b.push a) = fieldFromBits b + a * 2 ^ n := by
  simp [fieldFromBits, fromBits, Fin.foldl_succ_last]

private theorem mapFull {n : ℕ} (env : Environment Host) (x : Wire) (bits : Vector Wire n) :
    (fullBits x bits).map (Expression.eval env) =
      (bits.map (Expression.eval env)).push
        ((x.eval env - fieldFromBits (bits.map (Expression.eval env))) * (2^n : Host)⁻¹) := by
  unfold fullBits
  rw [Vector.map_push]
  have hf : (fieldFromBitsExpr bits).eval env = fieldFromBits (bits.map (Expression.eval env)) :=
    fieldFromBits_eval (eval := env) bits
  simp only [eval_sub, Expression.eval, hf]

private theorem twoPowNe (n : ℕ) : (2 ^ n : Host) ≠ 0 :=
  pow_ne_zero _ (by decide)

private theorem packFull {n : ℕ} (env : Environment Host) (x : Wire) (bits : Vector Wire n) :
    fieldFromBits ((fullBits x bits).map (Expression.eval env)) = x.eval env := by
  rw [mapFull, packPush, mul_assoc, inv_mul_cancel₀ (twoPowNe n), mul_one, add_sub_cancel]

private theorem fullAffine {n : ℕ} {x : Wire} {bits : Vector Wire n}
    (hx : Affine x) (hb : AffineW bits) : AffineW (fullBits x bits) := by
  intro i hi
  by_cases hil : i < n
  · rw [fullBits, Vector.getElem_push_lt hil]
    exact hb i hil
  · have : i = n := by omega
    subst i
    rw [fullBits, Vector.getElem_push_eq]
    exact Affine.mul_fconst _ (hx.sub (affine_fieldFromBitsExpr bits hb))

private theorem shortBitsChecked {aff : Prop} (n : ℕ) (x : Wire) (hx : aff → Affine x) :
    Shape.Checked aff (shortBits n x) (fun v => ∀ i : Fin (n+1), Affine v[i]) := by
  refine ⟨fun ha => ?_, ?_, fun k ha i => ?_⟩
  · unfold shortBits
    refine IsR1CSCirc.bind_out (IsR1CSCirc.witnessVector n _) fun w => ?_
    refine IsR1CSCirc.bind ?_ fun _ => IsR1CSCirc.pure _
    refine BigIntShape.IsR1CSCirc.forEach_mem (α := Wire) fun i k => ?_
    refine IsR1CSCirc.assertZero ?_ k
    have h := fullAffine (hx ha) (affineW_witnessVector_output n (x.bits n) w) i.val i.isLt
    exact isR1CSRow_mul h (h.sub (Affine.const 1))
  · unfold shortBits
    refine UsesIRCirc.bind (UsesIRCirc.witnessVector n _) fun _ => ?_
    refine UsesIRCirc.bind (UsesIRCirc.forEach (fun _ _ => UsesIRCirc.assertZero _ _)) fun _ =>
      UsesIRCirc.pure _
  · exact fullAffine (hx ha) (affineW_witnessVector_output n (x.bits n) k) i.val i.isLt

private theorem shortBitsCost (n : ℕ) (x : Wire) :
    CostIs (shortBits n x) ⟨n, n + 1⟩ := by
  unfold shortBits
  have hcount : (⟨n, 0⟩ + (⟨(n+1) * 0, (n+1) * 1⟩ + Count.zero) : Count) =
      ⟨n, n + 1⟩ := by
    show (⟨_, _⟩ : Count) = _; congr 1; simp [Count.zero]
  rw [← hcount]
  refine CostIs.bind (CostIs.witnessVector (F := Host) n _) fun bits => ?_
  refine CostIs.bind (CostIs.forEach (fun a m => CostIs.assertZero _ m)) fun _ => CostIs.pure _

private theorem shortBitsMeta (n : ℕ) (x : Wire) :
    Metadata.Facts (shortBits n x) := by
  constructor <;> intro k <;> simp only [shortBits, circuit_norm, seval]
  rw [Nat.add_comm n k]
  apply (Circuit.forEach.forAll ..).mpr
  intro i
  trivial

private theorem shortBitsSafe {j : Nat} (n : ℕ) {x : Wire} (hx : Access.Reads j x) :
    Access.Safe j (shortBits n x) (fun k v => ∀ i : Fin (n+1), Access.Reads k v[i]) := by
  intro k hk
  constructor
  · intro e e'
    unfold Operations.ComputableWitnesses Operations.forAllFlat
    simp only [shortBits, circuit_norm]
    constructor
    · intro he
      have hv : x.eval e.toEnvironment = x.eval e'.toEnvironment := Access.readsLater hx hk e e' he
      ext i hi
      simp [circuit_norm, hv]
    · rw [Nat.add_comm n k]
      apply (Circuit.forEach.forAll ..).mpr
      intro i
      trivial
  · intro i e e' he
    simp only [shortBits, circuit_norm, Nat.mul_zero, Nat.add_zero] at he ⊢
    let bits := Vector.mapRange n fun i => (var ⟨k + i⟩ : Wire)
    have hb : bits.map (Expression.eval e.toEnvironment) =
        bits.map (Expression.eval e'.toEnvironment) := by
      apply Vector.ext
      intro l hl
      simp only [bits, Vector.getElem_map, Vector.getElem_mapRange]
      exact he (k+l) (by omega)
    have hv : x.eval e.toEnvironment = x.eval e'.toEnvironment := Access.readsLater hx (hk.trans (Nat.le_add_right k n)) e e' he
    have heq : (fullBits x bits).map (Expression.eval e.toEnvironment) =
        (fullBits x bits).map (Expression.eval e'.toEnvironment) := by
      rw [mapFull, mapFull, hb, hv]
    simpa only [Vector.getElem_map] using
      congrArg (fun v : Vector Host (n+1) => v[i.val]) heq

private theorem shortBitsSound (env : Environment Host) (n : ℕ) (hm : 2^(n+1) < scalarPrime)
    (x : Wire) : soundJudge env (shortBits n x)
      (fun bits => (x.eval env).val < 2 ^ (n+1) ∧
        bits.map (Expression.eval env) = fieldToBits (n+1) (x.eval env)) := by
  intro k h
  simp only [shortBits, circuit_norm] at h ⊢

  let bits := Vector.mapRange n fun i => (var ⟨k + i⟩ : Wire)
  let bs := (fullBits x bits).map (Expression.eval env)
  have hb : ∀ (i : ℕ) (hi : i < n+1), bs[i] = 0 ∨ bs[i] = 1 := by
    intro i hi
    unfold bs
    rw [Vector.getElem_map]
    rcases mul_eq_zero.mp (h ⟨i,hi⟩) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hx : fieldFromBits bs = x.eval env := packFull env x bits
  exact ⟨hx ▸ fieldFromBits_lt bs hb, by rw [← hx, fieldToBits_fieldFromBits hm bs hb]⟩

private theorem rebuild {n : ℕ} {v : Host} (hx : v.val < 2 ^ (n+1)) :
    (fieldToBits n v).push ((v - fieldFromBits (fieldToBits n v)) * (2^n : Host)⁻¹)
      = fieldToBits (n+1) v := by
  let last := (fieldToBits (n+1) v)[n]
  have hd : fieldToBits (n+1) v = (fieldToBits n v).push last := by
    apply Vector.ext
    intro i hi
    by_cases hil : i < n
    · rw [Vector.getElem_push_lt hil, getElem_fieldToBits, getElem_fieldToBits]
    · have : i = n := by omega
      subst i
      rw [Vector.getElem_push_eq]
  have hp := fieldFromBits_fieldToBits hx
  rw [hd, packPush] at hp
  rw [hd]
  congr 1
  apply mul_right_cancel₀ (twoPowNe n)
  rw [mul_assoc, inv_mul_cancel₀ (twoPowNe n), mul_one]
  exact sub_eq_iff_eq_add'.mpr hp.symm

private theorem shortBitsComplete (env : ProverEnvironment Host) (n : ℕ)
    (x : Wire) (hx : (x.eval env.toEnvironment).val < 2 ^ (n+1)) :
    completeJudge env (shortBits n x) (fun bits =>
      bits.map (Expression.eval env.toEnvironment) = fieldToBits (n+1) (x.eval env.toEnvironment)) := by
  intro k h
  simp only [shortBits, circuit_norm] at h ⊢

  let bits := Vector.mapRange n fun i => (var ⟨k + i⟩ : Wire)
  have hlo : bits.map (Expression.eval env.toEnvironment) =
      fieldToBits n (x.eval env.toEnvironment) := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_map, getElem_fieldToBits]
    unfold bits
    rw [Vector.getElem_mapRange]
    exact h ⟨i,hi⟩
  have hall : (fullBits x bits).map (Expression.eval env.toEnvironment) =
      fieldToBits (n+1) (x.eval env.toEnvironment) := by
    rw [mapFull, hlo, rebuild hx]
  refine ⟨hall, ?_⟩
  intro i
  have hb := fieldToBits_bits (x := x.eval env.toEnvironment) i.val i.isLt
  rw [← hall, Vector.getElem_map] at hb
  exact mul_eq_zero.mpr (hb.imp_right sub_eq_zero.mpr)

/-- The zero-width check asserts equality to zero. All larger widths use
a scaled residual for the final bit, saving one witness and one row. -/
def compactBits (m : ℕ) (_hm : 2^m < scalarPrime) (x : Wire) : Circuit Host (Vector Wire m) :=
  match m with
  | 0 => Gadgets.toBits 0 (by decide) x
  | n + 1 => shortBits n x

instance compactBitsCost (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire) :
    Cost.HasCost (compactBits m hm x) ⟨m - 1, m - 1 + 1⟩ := by
  cases m with
  | zero => exact toBitsCost 0 hm x
  | succ n => exact ⟨shortBitsCost n x⟩

instance compactBitsMeta (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire) :
    Metadata.Facts (compactBits m hm x) := by
  cases m with
  | zero => exact toBitsMeta 0 hm x
  | succ n => exact shortBitsMeta n x

theorem compactBits_checked {aff : Prop} (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire)
    (hx : aff → Affine x) :
    Shape.Checked aff (compactBits m hm x) (fun v => ∀ i : Fin m, Affine v[i]) := by
  cases m with
  | zero => exact toBits_checked 0 hm x hx
  | succ n => exact shortBitsChecked n x hx

theorem compactBits_safe {n : Nat} (m : ℕ) (hm : 2 ^ m < scalarPrime) {x : Wire}
    (hx : Access.Reads n x) :
    Access.Safe n (compactBits m hm x) (fun k v => ∀ i : Fin m, Access.Reads k v[i]) := by
  cases m with
  | zero => exact toBits_safe 0 hm hx
  | succ m => exact shortBitsSafe m hx

theorem compactBits_sound (env : Environment Host) (m : ℕ) (hm : 2 ^ m < scalarPrime) (x : Wire) :
    soundJudge env (compactBits m hm x)
      (fun bits => (x.eval env).val < 2 ^ m ∧
        bits.map (Expression.eval env) = fieldToBits m (x.eval env)) := by
  cases m with
  | zero => exact toBits_sound env 0 hm x
  | succ n => exact shortBitsSound env n hm x

theorem compactBits_complete (env : ProverEnvironment Host) (m : ℕ) (hm : 2 ^ m < scalarPrime)
    (x : Wire) (hx : (x.eval env.toEnvironment).val < 2 ^ m) :
    completeJudge env (compactBits m hm x)
      (fun bits =>
        bits.map (Expression.eval env.toEnvironment) = fieldToBits m (x.eval env.toEnvironment)) := by
  cases m with
  | zero => exact toBits_complete env 0 hm x hx
  | succ n => exact shortBitsComplete env n x hx

end Solution.BabyJubJubScalarMulFixedBaseBLS12381.CrtCore
